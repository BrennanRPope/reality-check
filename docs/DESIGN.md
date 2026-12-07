# Design: where Reality Check is going

This page is the plan, not a description of what is built today. It records design ideas the owner set out on
Dec 7, 2026, so contributors can see where things are headed and argue with it before it is built. What exists
now is described in the [README](../README.md); each section below says what is new.

## The goal

In the owner's words: *"I want a tool that any researcher can use to ... see what a theory matches, what a theory
can claim, and then either choose a domain based on what they can see has been claimed, or have a goal like here's
the domain I want to be able to cover, and here's the pieces I haven't been able to prove yet."*

So Reality Check should answer two questions for anyone:

1. **Where do I stand?** For a theory: which targets it meets, which it claims but hasn't proved, and which it
   doesn't reach.
2. **Where should I work?** For a researcher: pick a domain from what has already been claimed, or name the domain
   you want to cover and get the list of pieces still unproved there.

Any theory can plug in. The theories already in the repo (Newton, general relativity, quantum mechanics, the
Standard Model, string theory and the rest) are worked examples of how to do it, not a privileged list.

## Version tags: what a claim was made against

Theories change. A proof made against one version of a theory may not hold for the next, and today nothing in the
repo says which version a proof was made against.

**The idea:** every claim and every proof records the version of the theory it was made against. When a theory
moves on, anyone can see which results were made against the current version and which need checking again.

There is no standard way to version a physical theory. Today people pin one by a paper and its arXiv version
(v1, v2, ...), by a named variant (for example "MSSM" or "Type IIB"), or by the data set its numbers were fitted
to (for example "Planck 2018"). A version tag here can be any of these, written as plain text, as long as a reader
can find exactly what was meant. Each answer sheet would say which version it describes, and each claim would carry
that tag.

## Forks: a theory with variants

Theories fork. String theory has many variants; the Standard Model has many extensions; "Standard Model + general
relativity" already joins two theories in this repo.

**The idea:** each fork is its own folder on the main branch, with a short note naming its parent fork. Forks are
**not** git branches. Folders keep every variant visible side by side, in one place, scored by the same run; git
branches would hide variants from each other and muddy which results belong to which.

A fork's folder holds its own answer sheet and version tag. It may reuse its parent's proofs, and the note says
what it changes.

## The default fork

When a theory has several forks, one of them is marked as its **default**: the main line most people mean by the
theory's name.

- The default is set **top down**: it is a property of the theory itself, one line in the theory's own folder
  naming which fork is the default. A fork never declares itself the default.
- Because it is one line in a file, anyone can see it and the history records every change.
- Changing a default goes through a pull request, decided by the contributors' consensus or a vote.
- Whoever first adds a theory picks its first default.

## The main map

The front-page map and score table show a chosen set of theories, not everything in the repo. That set is one
**list file** at the top of the repo naming the theories the map includes; for each one, the map shows its default
fork. A single list is easier to manage than a flag on every theory.

- Changing the list goes through a pull request, the same way as changing a default.
- Theories not on the list stay in the repo, are scored by the same run, have their own pages and can be searched.

## What this asks of contributors

Nothing changes for an existing answer sheet until this is built. Once it is, adding a theory will mean: add a
folder, name its parent fork if it has one, give its version tag, and fill in the answer sheet as today. Ideas,
objections and better schemes are welcome as issues or pull requests against this page.
