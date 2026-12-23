# Seventeen unit squares

*New on 23 December 2026: the proof now also covers what all the best packings look like.*

**Theorem.** The smallest square that holds seventeen unit squares, turned as you like and without overlap, has the side
4.67553009360455…, the side of the packing that John Bidwell found in 1998.

**All best packings.** A packing in a square of this side is, up to its eight symmetries and the numbering, one of these: thirteen squares have
fixed places, two tilted squares can slide, the square in a corner can slide along the wall, and one loose square can move a little and turn
between about -5.87° and 7.46°. Simple inequalities say how far, and every position they allow is a packing.

This folder is a complete proof of both in Lean 4. `Seventeen/Statement.lean` says exactly what the first theorem claims, in 38 lines, and needs
only the definitions of a unit square and of a packing; `Seventeen/AllBest.lean` does the same for the second, in 53 lines. The last lines of
`Seventeen.lean` make the build fail if anything else than these statements is proved, or if a proof uses more than Lean's three standard axioms.

## Check it yourself

You need Lean's installer [elan](https://lean-lang.org/install), about 11 GB of disk (Lean 3 GB, Mathlib 7 GB) and, once, the internet for the compiled Mathlib.

    lake exe cache get && lake build

On an Apple M4 Pro, Lean needs about 780 seconds of processor time for our files, ten minutes with 4 processes. This was measured while the
Mac was busy with other work. One process needs at most 3.3 GB, and most of that is Mathlib files that all
processes share. With little memory: `LEAN_NUM_THREADS=2 lake build`.

`./check.sh` first compares every file with its checksum in `files.txt`. Then it does the same from scratch, with as many processes as your
memory and processor allow (fewer: `LEAN_NUM_THREADS=2 ./check.sh`), and lets Lean's second program, `leanchecker`, read every compiled file of this folder again.

## What you have to trust

- That `Seventeen/Statement.lean` and `Seventeen/AllBest.lean` say what you mean by the theorems. Please read them.
- Lean's kernel with its arithmetic for large numbers, and the axioms `propext`, `Classical.choice` and `Quot.sound`.
- The compiled Mathlib that `lake exe cache get` downloads. If you don't want to trust it, leave this command out: Lean then compiles
  Mathlib itself, which takes hours.

You need not trust the programs that searched for the certificates, nor the certificates. No step relies on Lean's compiler
(no `native_decide`), and there is no `sorry`. An early version of our checker accepted false certificates, for cells that squares can
occupy together; we found this while proving the checker correct, and `Checker/Sound.lean` is that proof for the present one.

## How the proof goes

1. **The packings exist** (`Bidwell/`). Two equations determine Bidwell's two angles, and with them seventeen squares fit, in every position that
   the second theorem allows.
2. **Cells** (`Cells/`). Every centre lies in one of 21 cells, and two centres never share one. So in a box of this size seventeen squares
   occupy 17 of the 21 cells. That leaves 5,985 choices.
3. **Groups** (`Certificates/`). 74 groups of 10 to 17 cells can't all be occupied at once. Up to the eight symmetries of the box, one of
   them lies in every choice except Bidwell's own.
4. **One kind of step** (`Checker/`) proves all this: a square cuts a triangle off the region where another one can still be. The
   certificates list the triangles, Lean checks each of them, and `Checker/Sound.lean` proves that this is enough.
5. **The chain** (`Chain/`, `Meaning/`). For Bidwell's own choice the same steps squeeze every square into a small place and a small range
   of angles.
6. **The last step** (`LastStep/`). There the contacts of the squares, added up with the right weights, show that the box can't be smaller.
7. **All best packings** (`Best/`). In a box of exactly this side the same sum leaves no room at all: every contact in it is tight, and this fixes
   thirteen squares. The contacts of the other four give the inequalities. The search in steps 2 to 5 is not repeated, because it finds every
   packing in a box of side at most 4.6756.

Almost every file starts with a few sentences on what it does, and `Seventeen.lean` lists them in reading order. The first lines of
`Checker/Load.lean` explain the certificates. `files.txt` gives lines, bytes and SHA-256 of every file, so that a damaged or cut off one
is noticed.

## The written version

`paper.pdf` gives the proof of the first theorem in ordinary mathematical language. What it doesn't cover yet:

- **the second theorem**: neither the exact list of the best packings, nor the proof that each of them is one, nor the proof that there are
  no others. For now these stand only in the Lean files `AllBest.lean`, `Bidwell/` and `Best/`, whose comments explain them;
- **the changes since the first public version**, which it describes: its counts of files, lines and seconds are those of that version, and where
  it says that nothing is known here about other packings of the same side, that is out of date.

## State

Every statement here has been checked by Lean. The proof was built from scratch on 23 December 2026; `goal`, `allBest` and `minSide_17` depend only on
`propext`, `Classical.choice` and `Quot.sound`, and Lean's second program `leanchecker` accepted all files. `nanoda`, a checker written
independently of Lean, accepted `allBest` with everything behind it, Mathlib included, and before that `goal` in the first public version.

Not proved here: that the best packings together form a six-dimensional ball, as DrTorkal's description also says.

The proof, the programs and the texts were written by AI agents (Claude). No person has reviewed the proof yet.

## Credits

- **John Bidwell** found the packing in 1998. Erich Friedman's survey *Packing Unit Squares in Squares* (Electronic Journal of Combinatorics,
  Dynamic Survey DS7) made it known.
- **DrTorkal** published the short proof that this one follows on 15 December 2026
  ([jlevy/squares, issue 1253](https://github.com/jlevy/squares/issues/1253)): cells, excluded groups, regions of centres for ranges of
  angles, the coordinates of the packing, and the description of all best packings, which `AllBest.lean` follows.
- **Oscar Fitzharding** wrote the first Lean proof of the theorem that we know
  ([sq17-lean](https://github.com/ofitzharding/sq17-lean)), on a different route. The form of the basic definitions comes from there.
- The **Squares Project** of jlevy ([jlevy/squares](https://github.com/jlevy/squares)) collected and reviewed the proofs. The two equations for
  Bidwell's angles, with their intervals, and a review of DrTorkal's proof come from there.
- **FFMeat** proved the case of 28 squares in Lean ([packing-28-unit-squares](https://github.com/FFMeat/packing-28-unit-squares)). We read the
  notes on that checker before we wrote ours. No code or text comes from there.
- **Lean** and **Mathlib** by their communities.

The licences are in `LICENSES.md`.
