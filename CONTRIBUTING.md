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
   `../.worktrees/lean-sieve/<type>/<slug>/` and prints the path.
2. Work in that directory.
3. Check: `scripts/agent check`. This runs `scripts/task check`, the same command that CI runs.
4. Commit: `scripts/agent commit "<message>"`.
5. Open the pull request: `scripts/agent pr`. Add `--draft` for a draft.
6. Stay current: `scripts/agent sync` rebases the branch onto `origin/main`.
7. Merge: `scripts/agent land`. The command refuses a tree with uncommitted changes and a
   pull request whose head is not the local `HEAD`. It rebases the branch when the branch is
   behind `origin/main`, pushes, waits for the CI runs of the head commit, merges by squash,
   and removes the worktree and the branch. After a stop, correct the cause that the command
   names and run the command again.
8. After a merge that `land` did not make: `scripts/agent done` removes the worktree and the
   branch.

Run `commit`, `pr` and `land` each as its own command and read the exit status. Do not chain
them, and do not send their output through a pipe such as `| tail`: the pipe hides a failure,
and the next command then runs on a commit that does not exist.

`land` waits 300 s for the first CI run to appear and 3600 s for the runs to finish. Set
`AGENT_LAND_REGISTER_TIMEOUT` and `AGENT_LAND_TIMEOUT` to change the two limits, in seconds.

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
| `scripts/task test` | Runs the audit and the workflow tests |
| `scripts/task build` | Builds every library |
| `scripts/task check` | All of the above |
| `scripts/task kernel` | Replays every declaration through the kernel in a new process |
| `scripts/task kernel:project` | Replays the declarations of this project and what they depend on |
| `scripts/task kernel:scope` | Prints the replay that the branch needs: `project` or `none` |
| `scripts/task compare` | Judges each audited proof against its statement with `lake comparator` |

`check` and the hooks do not run the last four verbs. CI runs them.

- `scripts/task kernel` runs `lake check`. The command exports the default targets and their
  imports, Mathlib included, and replays the export. The replay takes about 4 minutes on a
  laptop and about 12 minutes in CI. CI runs it on each push to `main`.
- `scripts/task kernel:project` exports the declarations of the modules of this project and
  each declaration that they depend on, then replays that export with
  `lake check --from-export`. It takes about 40 seconds. CI runs it on a pull request that
  changes a `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `vendor/`,
  `scripts/task` or the CI workflow. Another pull request skips the replay.
  `scripts/task kernel:scope` applies this rule.
- `scripts/task compare` writes one theorem without a proof for each `audit` line, in
  `.lake/audit-holes/`, then runs `lake comparator`. The comparator reads exports, so a proof
  file cannot change what it checks. A proof file can change what the `audit` command does:
  `Audit.lean` imports the proofs. CI runs the verb with each replay.

On Linux the three commands need `bwrap` (package `bubblewrap`). On other systems they run
without the sandbox, and CI runs the sandboxed commands.

Lean has no source formatter, so `scripts/task fmt` does nothing.

## Mathematics

Read [docs/conventions.md](docs/conventions.md) before you add a statement or a proof.
The two rules that matter most: a statement goes in `Challenge/` and imports only Mathlib,
and a proved statement gets an `audit` line in `Audit.lean`.

No tool checks that a statement says what the mathematics says. A pull request that adds or
changes a statement in `Challenge/` needs a statement review by someone who did not write the
statement. The procedure is in [docs/statement-review.md](docs/statement-review.md). The
reviewer records the result in the pull request.
