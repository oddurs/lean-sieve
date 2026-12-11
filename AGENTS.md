# Instructions for agents

Read [docs/conventions.md](docs/conventions.md) before you change a `.lean` file.

## Workflow

- Never commit to the default branch. Never push to it. Never pass `--no-verify`.
- One unit of work is one worktree, one branch, one pull request. Do not share a checkout
  with another agent.
- Start with `scripts/agent start <type>/<slug>` and work in the directory it prints.
- Write each temporary file in the scratch directory that `start` prints, and in no directory
  that another agent uses. `scripts/agent scratch` prints the path again.
- Open the pull request with `scripts/agent pr --body-file <path>`. Read the first line of
  the description that the command prints, and confirm that it is yours.
- Run `scripts/agent check` before `scripts/agent commit` and `scripts/agent pr`.
- Merge with `scripts/agent land`. The command rebases, waits for CI on the head commit,
  merges by squash and removes the worktree. Do not merge by hand.
- Run each of `commit`, `pr` and `land` as its own command, and read its exit status. Do not
  chain them or send their output through a pipe: a pipe hides a failure.
- After a merge that `land` did not make, run `scripts/agent done`.
- Use Conventional Commits. The body says why.

## The one interface

Call the toolchain through `scripts/task` only: `fmt`, `fmt:check`, `lint`, `test`, `build`,
`kernel`, `check`. CI and the hooks call the same verbs.

## Attribution

Do not name a tool, a model or a vendor as an author in a commit, a trailer, a pull request,
a comment, a doc or a release note. Do not add a tracked file or directory named after a tool.

## Statements

- Do not edit a file in `Challenge/` as part of a proof. A statement change is its own pull
  request.
- Do not weaken a statement to make a proof pass. If a statement is false, prove the
  negation or give a counterexample, and report it.
- Do not move the difficulty into a helper lemma that restates the goal.
- Do not cite a result as known without a reference that you have read.

The kernel does not check a statement against the mathematics. Before the merge, a reviewer
who did not write the statement follows [docs/statement-review.md](docs/statement-review.md)
for each new or changed statement in `Challenge/`. The reviewer records the result in the
pull request.

## Proofs

- No `sorry`, no `axiom`, no `native_decide`.
- Add the `audit` line in `Audit.lean` in the same pull request as the proof.
- Report what the build printed. Do not report a step you did not watch pass.
