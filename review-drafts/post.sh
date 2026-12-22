#!/bin/bash
# Posts each draft as a comment on its issue in lefttosolve2/open-math-agents.
# Run from this folder with the GitHub CLI logged in to your account. Read each draft first.
set -e
for f in [0-9]*.md; do
  n=${f%.md}
  echo "Posting $f to issue #$n"
  gh issue comment "$n" --repo lefttosolve2/open-math-agents --body-file "$f"
  sleep 5
done
