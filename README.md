# Seventeen unit squares

**Theorem.** The smallest square that holds seventeen unit squares, turned as you like and without overlap, has the side
4.67553009360455…, the side of the packing that John Bidwell found in 1998.

This folder is a complete proof in Lean 4. `Seventeen/Statement.lean` says exactly what is claimed, in 38 lines, and needs only the
definitions of a unit square and of a packing. The last lines of `Seventeen.lean` make the build fail if anything else than this
statement is proved, or if the proof uses more than Lean's three standard axioms.

## Check it yourself

You need Lean's installer [elan](https://lean-lang.org/install), about 11 GB of disk (Lean 3 GB, Mathlib 7 GB) and, once, the internet for the compiled Mathlib.

    lake exe cache get && lake build

On an Apple M4 Pro, Lean needs about 750 seconds of processor time for our files. This was measured while the Mac was in low power mode and
busy with other work; there it took 15 minutes with 6 processes. One process needs at most 3.35 GB, and most of that is Mathlib files that all
processes share. With little memory: `LEAN_NUM_THREADS=2 lake build`.

`./check.sh` first compares every file with its checksum in `files.txt`. Then it does the same from scratch, with as many processes as your
memory and processor allow (fewer: `LEAN_NUM_THREADS=2 ./check.sh`), and lets Lean's second program, `leanchecker`, read every compiled file of this folder again.

## What you have to trust

- That `Seventeen/Statement.lean` says what you mean by the theorem. Please read it.
- Lean's kernel with its arithmetic for large numbers, and the axioms `propext`, `Classical.choice` and `Quot.sound`.
- The compiled Mathlib that `lake exe cache get` downloads. If you don't want to trust it, leave this command out: Lean then compiles
  Mathlib itself, which takes hours.

You need not trust the programs that searched for the certificates, nor the certificates. No step relies on Lean's compiler
(no `native_decide`), and there is no `sorry`. An early version of our checker accepted false certificates, for cells that squares can
occupy together; we found this while proving the checker correct, and `Checker/Sound.lean` is that proof for the present one.

## How the proof goes

1. **The packing exists** (`Bidwell/`). Two equations determine Bidwell's two angles, and with them seventeen squares fit.
2. **Cells** (`Cells/`). Every centre lies in one of 21 cells, and two centres never share one. So in a box of this size seventeen squares
   occupy 17 of the 21 cells. That leaves 5,985 choices.
3. **Groups** (`Certificates/`). 74 groups of 10 to 17 cells can't all be occupied at once. Up to the eight symmetries of the box, one of
   them lies in every choice except Bidwell's own.
4. **One kind of step** (`Checker/`) proves all this: a square cuts a triangle off the region where another one can still be. The
   certificates list the triangles, Lean checks each of them, and `Checker/Sound.lean` proves that this is enough.
5. **The chain** (`Chain/`, `Meaning/`). For Bidwell's own choice the same steps squeeze every square into a small place and a small range
   of angles.
6. **The last step** (`LastStep/`). There the contacts of the squares, added up with the right weights, show that the box can't be smaller.

Almost every file starts with a few sentences on what it does, and `Seventeen.lean` lists them in reading order. The first lines of
`Checker/Load.lean` explain the certificates. `files.txt` gives lines, bytes and SHA-256 of every file, so that a damaged or cut off one
is noticed.
The proof in ordinary mathematical language is in `paper.pdf`.

## State

Every statement here has been checked by Lean. The proof was built from scratch on 23 December 2026; `goal` and `minSide_17` depend only on
`propext`, `Classical.choice` and `Quot.sound`, and Lean's second program `leanchecker` accepted all files. `nanoda`, a checker written
independently of Lean, accepted the theorem with everything behind it, Mathlib included.

The proof, the programs and the texts were written by AI agents (Claude). No person has reviewed the proof yet.

## Credits

- **John Bidwell** found the packing in 1998. Erich Friedman's survey *Packing Unit Squares in Squares* (Electronic Journal of Combinatorics,
  Dynamic Survey DS7) made it known.
- **DrTorkal** published the short proof that this one follows on 15 December 2026
  ([jlevy/squares, issue 1253](https://github.com/jlevy/squares/issues/1253)): cells, excluded groups, regions of centres for ranges of
  angles, and the coordinates of the packing.
- **Oscar Fitzharding** wrote the first Lean proof of the theorem that we know
  ([sq17-lean](https://github.com/ofitzharding/sq17-lean)), on a different route. The form of the basic definitions comes from there.
- The **Squares Project** of jlevy ([jlevy/squares](https://github.com/jlevy/squares)) collected and reviewed the proofs. The two equations for
  Bidwell's angles, with their intervals, and a review of DrTorkal's proof come from there.
- **FFMeat** proved the case of 28 squares in Lean ([packing-28-unit-squares](https://github.com/FFMeat/packing-28-unit-squares)). We read the
  notes on that checker before we wrote ours. No code or text comes from there.
- **Lean** and **Mathlib** by their communities.

The licences are in `LICENSES.md`.
