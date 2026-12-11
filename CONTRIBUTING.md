# Contributing

## Set up once

```sh
scripts/setup
scripts/agent doctor
```

## Workflow

One unit of work is one worktree, one branch and one pull request. `main` advances only
through a merged pull request; a local hook and branch protection both refuse a direct push.

1. Start: `scripts/agent start <type>/<slug>`. The type is one of `feat fix chore docs perf
   refactor test`. The command creates the branch from `origin/main` in
   `../.worktrees/lean-sieve/<type>/<slug>/` and prints the path. It also creates and prints
   the scratch directory of the branch.
2. Work in that directory. Write each temporary file, the pull request description included,
   in the scratch directory of the branch. `scripts/agent scratch` prints its path.
3. Check: `scripts/agent check`. This runs `scripts/task check`, the same command that CI runs.
4. Commit: `scripts/agent commit "<message>"`.
5. Open the pull request: `scripts/agent pr --body-file <path>`. The file is the
   description. The command prints the first line of the description that the server holds,
   and it fails when that line is not the first line of the file. A second run replaces the
   description. Add `--draft` for a draft. Without `--body-file`, the commits give the
   description.
6. Stay current: `scripts/agent sync` rebases the branch onto `origin/main`. Two pull
   requests that each add a proof file both add a line to the import list of
   `LeanSieve.lean`. When that file is the only file with a conflict, and each line of the
   conflict is an import line, the command keeps the import lines of both sides, sorted, each
   one time. It prints that it resolved an import conflict, and it continues. It stops on
   each other conflict. `land` rebases in the same way.
7. Merge: `scripts/agent land`. The command refuses a tree with uncommitted changes. It
   rebases the branch when the branch is behind `origin/main`, pushes, waits for the CI runs
   of the head commit, merges by squash, and removes the worktree, the branch and the scratch
   directory. GitHub shows a push in the pull request some seconds late. So the command
   waits until the pull request shows the local `HEAD`, when the pull request shows a commit
   that the branch holds or held before a rebase. It refuses at once a pull request that
   shows another commit. After a stop, correct the cause that the command names and run the
   command again. A worktree runs the `scripts/agent` of its own branch, and an old branch
   has an old script. For such a branch, run `scripts/agent land <number>` in the primary
   checkout, with the number of the pull request. The command then works in the worktree
   that holds the branch of that pull request. `scripts/agent queue <number>...` in the
   primary checkout lands several pull requests in the given order. It stops at the first
   pull request that does not land, and it prints which pull requests landed.
8. After a merge that `land` did not make: `scripts/agent done` removes the worktree, the
   branch and the scratch directory.

Run `commit`, `pr` and `land` each as its own command and read the exit status. Do not chain
them, and do not send their output through a pipe such as `| tail`: the pipe hides a failure,
and the next command then runs on a commit that does not exist.

The scratch directory of a branch is `agent-scratch/lean-sieve-<id>/<type>-<slug>/` under
`TMPDIR`, or under `AGENT_SCRATCH_DIR` when that variable is set. Only its owner can read it.
One directory for each branch keeps the files of two people apart: two people who shared one
directory each posted the description of the other's pull request.

The pre-commit hook refuses each commit when it cannot name the default branch of `origin`,
because a commit on the default branch would then pass. `git remote set-head origin --auto`
resolves the name. The first commit of a new repository is the one exception.

`land` waits 120 s for the pull request to show the local `HEAD`, 300 s for the first CI run
to appear and 3600 s for the runs to finish. Set `AGENT_LAND_HEAD_TIMEOUT`,
`AGENT_LAND_REGISTER_TIMEOUT` and `AGENT_LAND_TIMEOUT` to change the three limits, in seconds.

Pull requests are squash-merged. A solo maintainer cannot approve their own pull request,
so the required number of approvals is 0. The required status check is `required`.

## Commits

Use [Conventional Commits](https://www.conventionalcommits.org/): `type(scope)!: subject`.
Write the subject in the imperative, at most 72 characters, with no trailing period.
The body says why the change exists. A commit message does not credit a tool.

## Checks

| Command | Effect |
|---|---|
| `scripts/task lint` | Checks statement-file imports, then builds with warnings as errors |
| `scripts/task test` | Runs the audit, the check of the audit lines and the workflow tests |
| `scripts/task audit:lines` | Checks the type and the axioms of each audited proof outside the project |
| `scripts/task build` | Builds every library |
| `scripts/task check` | All of the above |
| `scripts/task kernel` | Replays every declaration through the kernel in a new process |
| `scripts/task kernel:project` | Replays the declarations of this project and what they depend on |
| `scripts/task kernel:scope` | Prints the replay that the branch needs: `project` or `none` |
| `scripts/task compare` | Judges each audited proof against its statement with `lake comparator` |
| `scripts/task cheats` | Builds each known cheat in a copy of the project and requires that `compare` rejects it |

`check` and the hooks do not run the last five verbs. CI runs them.

- `scripts/task kernel` runs `lake check`. The command exports the default targets and their
  imports, Mathlib included, and replays the export. The replay takes about 4 minutes on a
  laptop and about 12 minutes in CI. CI runs it on each push to `main`.
- `scripts/task kernel:project` exports the declarations of the modules of this project and
  each declaration that they depend on, then replays that export with
  `lake check --from-export`. It takes about 40 seconds. CI runs it on a pull request that
  changes a `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `vendor/`,
  `scripts/task`, `scripts/test-cheats` or the CI workflow. Another pull request skips the replay.
  `scripts/task kernel:scope` applies this rule.
- `scripts/task compare` writes one theorem without a proof for each `audit` line, in
  `.lake/audit-holes/`, then runs `lake comparator`. The comparator reads exports, so a proof
  file cannot change what it checks. A proof file can change what the `audit` command does:
  `Audit.lean` imports the proofs. CI runs the verb with each replay. `lake comparator` can
  take the export of `kernel:project` in place of its own. CI does not use that: the
  comparator makes its export in the sandbox, and `kernel:project` makes its export outside.
- `scripts/task audit:lines` reads each line `audit Challenge.<Statement> by <proof>` of
  `Audit.lean` as text. `scripts/audit-lines.lean` then checks that the proof has the
  statement as its type and depends on the three permitted axioms only. The program imports
  no file of the project, so a proof file cannot replace its syntax. It takes about 7 seconds,
  and `scripts/task test` runs it. It does not run the kernel, and it trusts each `.olean`
  file, so it passes a declaration that a proof file added with the kernel check off.
  `compare` rejects that declaration, and `compare` stays the judge.
- `scripts/task cheats` runs `scripts/test-cheats`. The test needs a built project. It
  copies the project to `.lake/cheats/`, without the dependencies, and writes one change
  after another into a copy. It first requires that each copy builds and is built already.
  The first cheat replaces the syntax of the `audit` command. The second cheat adds a theorem
  with the kernel check off. The `audit` command accepts both, and the test requires that
  `compare` rejects each with the expected message. The third change is a proof that rests on
  a new axiom, and `audit:lines` must reject it. The test does not run `compare` on a copy
  without a cheat: CI runs `compare` on the project, and a judge that fails for a reason of
  the copy gives another message than the expected one. The changes run in two lanes at the
  same time, each in a copy of its own. The test takes about 90 seconds on a laptop. CI
  runs it with each replay. A new cheat gets a case in this test in the pull request that
  reports it.

On Linux the three commands need `bwrap` (package `bubblewrap`). On other systems they run
without the sandbox, and CI runs the sandboxed commands.

Lean has no source formatter, so `scripts/task fmt` does nothing.

### CI

CI has four parts. `check` runs `scripts/task check` for each commit. `compare`, `cheats` and
the replay run at the same time, each in a job of its own, for a push to `main` and for a
pull request that needs the replay. The job `required` fails unless each of them passed. It
accepts a skipped job only when `scripts/task kernel:scope` printed `none`.

A push to `main` builds each library from the sources and then saves the build. A pull
request restores the newest saved build with the same toolchain, manifest and lakefile, and
Lake builds only what differs. The restored build cannot make a check pass that fails
without it:

- Lake does not trust the time of a file. It computes a hash for each module from the text
  of the source, the hashes of the imports, the options and the toolchain. It builds a
  module again when that hash is not the hash that the build recorded.
- A module that Lake does not build again gives its recorded warnings again. So
  `lake build --wfail` fails on a warning of a restored module.
- `compare` and the replay export the declarations of the build of the run, and the kernel
  checks the export in a new process. A restored file with a false proof fails there.
- Only a run of `main` saves a build, and that run restores none. GitHub does not let a pull
  request write a cache that `main` or another pull request reads.

A pull request can change the workflow, and with it the cache of that pull request alone. A
reviewer must read each change to `.github/workflows/ci.yml`. The run of `main` after the
merge builds from the sources and runs each check, the replay of Mathlib included.

## Mathematics

Read [docs/conventions.md](docs/conventions.md) before you add a statement or a proof.
The two rules that matter most: a statement goes in `Challenge/` and imports only Mathlib,
and a proved statement gets an `audit` line in `Audit.lean`.

No tool checks that a statement says what the mathematics says. A pull request that adds or
changes a statement in `Challenge/` needs a statement review by someone who did not write the
statement. The procedure is in [docs/statement-review.md](docs/statement-review.md). The
reviewer records the result in the pull request.
