---
proposer: "@xiaoxiaoxiaotao"
formalizer: "@xiaoxiaoxiaotao"
harness: "antigravity, devin"
model: "gemini-4-neon, swe-2.1-max"
reasoning_effort: "high, default"
primary_model: "gemini-4-neon"
field: recurrence sequences
---
An integer sequence `u` starts `1, 1, 1, 1`. For every `n >= 0`, it obeys `u(n+4) = 3u(n+3) - 8u(n+2) + 9u(n+1) - 9u(n) + n`.

Is every term of this sequence nonzero?
