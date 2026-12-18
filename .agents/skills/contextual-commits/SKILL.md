---
name: contextual-commits
description: >-
  Write commits that preserve the intent, decisions, rejected alternatives,
  constraints, and learnings behind code changes. Use when committing code,
  finishing a task, or when the user asks to commit. Keeps a Conventional
  Commit subject and tells the reasoning in labelled paragraphs in the body.
license: MIT
---

# Contextual Commits

Write commits that tell a coherent story of a change: what the user needed,
what was built, what was ruled out, and what limits shaped it. The reader of
the commit was not in the room; the commit body is what remains after the
session ends.

**A plain Conventional Commit is better than invented context.** If the
subject and diff already tell the whole story, omit the body.

## Commit Format

The subject is a standard Conventional Commit and the only place a scope
appears. The body is a short story in labelled paragraphs.

```text
feat(rankings): add --heavy to rank by intelligence within the cost cap

intent: The user wanted to see the smartest models under $10, not the best
value for the price.

decision: --heavy ranks on the intelligence index alone and the cheaper
model wins a tie, so free models take their place by intelligence instead
of being pinned to the top.

rejected: Sorting by an inverted value score, or adding a numeric score
mode, because price would still influence the order.

constraint: The existing $10 blended cost cap stays in force in both modes,
so --heavy alone answers "what is the smartest model I can afford".
```

Read top to bottom, the body is one account of the change. Read by label,
each part of the reasoning can be found without reading the rest.

### Subject Line

Follow Conventional Commits exactly. Nothing changes here:

- `feat(auth): implement Google OAuth provider`
- `fix(payments): handle currency rounding edge case`
- `refactor(notifications): extract digest scheduling logic`

The subject scope is the domain a future search will look for. Use the
project's established vocabulary and keep the same scope for the same
concept across commits. Do not put a scope in body labels.

### Labelled Paragraphs

Each body paragraph starts with a label and a colon: `intent:`, `decision:`,
`rejected:`, `constraint:`, or `learned:`. The rest of the paragraph is
complete prose and may wrap across lines. Separate paragraphs with a blank
line.

Use only the labels that carry useful context, in this order: `intent`,
`decision`, `rejected`, `constraint`, `learned`. Omit missing labels; write
no body if none add value.

- **`intent:`** What the user wanted and why, in their terms. Use when the
  motivation is not obvious from the subject. Do not invent it when unknown.
- **`decision:`** The chosen approach and why it works. Use when a real
  choice was made; do not repeat what the diff already shows.
- **`rejected:`** A meaningful alternative and the specific reason it was
  ruled out. Always include the reason; it prevents future sessions from
  re-proposing a dead end.
- **`constraint:`** A non-obvious limit or dependency and the approach it
  shaped. Use only when it influenced the work.
- **`learned:`** A verified discovery that would save future work, with its
  condition or evidence. Use only when it is not obvious from the diff.

Each decision and rejection must make its reasoning explicit: name the
alternative or choice, then say why it wins or fails. Keep conditions,
versions, and degree of certainty intact so later readers are not misled.

## Before You Write the Commit

1. **Determine the commit scope.** Check `git status --short` and
   `git diff --cached`.
   - If the user explicitly asks to commit staged changes, commit exactly
     that set. Do not include unstaged or untracked files.
   - If the user asks to commit a specific task, include only that task's
     changes. If the index contains unrelated work, stop and ask; never
     silently unstage or discard someone else's changes.
   - If nothing is staged and the user asks to commit the current work,
     stage only the authorized changes and review `git diff --cached`.
2. **Check the evidence.** Use reasoning the user stated, you observed during
   the work, or that appears in a relevant source. The diff establishes what
   changed, not why or what was rejected.
3. **Cover the commit honestly.** Write a subject that accurately describes
   the whole commit. Add only paragraphs whose reasoning you can support;
   body paragraphs do not need to cover every file or change. If you lack
   context for part of the commit, do not invent an explanation for it.
4. **Write and verify the message.** Use a quoted heredoc so blank lines and
   characters such as `$` are preserved, then read the saved message back.

```sh
git commit -F - <<'EOF'
feat(rankings): add --heavy to rank by intelligence within the cost cap

intent: The user wanted to see the smartest models under $10, not the best
value for the price.

rejected: Inverting the value score would still let price affect the order.
EOF

git log -1 --format=%B
```

Only inspect the new commit after `git commit` succeeds. Every label must
start a paragraph on its own physical line, not as a literal `\n` sequence.
If the saved message is wrong, report it and correct it only if authorized
and safe; never silently rewrite published history.

## When You Lack Conversation Context

Staged changes may include work you did not produce in this session — prior
session output, another agent's changes, or manual edits. For any change where
you lack the reasoning trail, write only what is clearly evidenced. Do not
speculate about intent, rejected alternatives, constraints, or learnings.

A clean Conventional Commit subject with no body is always better than
fabricated context. Never include secrets or sensitive conversation details.

## Git Workflows

Contextual commits preserve their bodies through regular merges, rebases,
and cherry-picks. When squashing, carry the useful labelled paragraphs into
the final commit message and make them read as one coherent story; do not
assume the hosting platform will preserve the original bodies.

Older commits may use scoped action lines such as `decision(auth): ...`.
Leave old history unchanged. New commits use the labelled paragraphs above;
`git-recall` understands both forms.

## Rules

1. **Keep the subject a Conventional Commit.** The subject is the only place
   a scope appears.
2. **Use labelled paragraphs in the body.** Start each paragraph with one of
   the five labels and a colon; no scope in the label.
3. **Only write signal.** If the diff already explains it, leave it out. If
   nothing needs explaining, write no body.
4. **Tell a coherent story.** Each paragraph is complete prose; use enough
   sentences to explain the reasoning, not a one-line fragment.
5. **Explain why.** Decisions and rejections always state their reason.
6. **Capture the user's intent in their words.** Do not present your
   interpretation as their stated goal.
7. **Use consistent scopes in subjects.** Same concept, same scope across
   commits.
8. **Don't fabricate context.** If you were not part of the reasoning and
   cannot support it from evidence, omit it.
