#!/bin/sh
# Builds Theorem 2. Some files of whitney-lean need much memory (up to 12 GB), so its files are
# built one after another and not at the same time.
set -e
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
for m in \
  WhitneyLean.Difference \
  WhitneyLean.Modulus \
  WhitneyLean.BestApprox \
  WhitneyLean.Constant \
  WhitneyLean.OrderOne \
  WhitneyLean.HalfLine \
  WhitneyLean.Alternation \
  WhitneyLean.ThirdCore \
  WhitneyLean.Third \
  WhitneyLean.Contacts \
  WhitneyLean.Chord \
  WhitneyLean \
  Kryakin.Basic \
  Kryakin.Primitive \
  Kryakin.Reduction \
  Kryakin.Orders \
  Kryakin.Means \
  Kryakin.Three \
  Kryakin.Four \
  Kryakin.Saving \
  Kryakin.Grid \
  Kryakin.Five \
  Kryakin.Six \
  Kryakin.SevenToNine \
  Kryakin.TenEleven \
  Kryakin.Twelve \
  Kryakin.Thirteen \
  Kryakin.Fourteen \
  Kryakin.Results \
  Kryakin.Adjacent \
  Kryakin.Weights \
  Kryakin.Inside \
  Kryakin.Scale \
  Kryakin.Bernstein \
  Kryakin.BernsteinOps \
  Kryakin.Numeric \
  Kryakin.Deviation \
  Kryakin.Finite \
  Kryakin.TwentyFiveToThirty \
  Kryakin.Pair \
  Kryakin.ThirtyOneToFifty \
  Kryakin.FiftyOneToSixty \
  Kryakin.Theorem \
  Kryakin.Packed \
  Kryakin.Orders61To126 \
  Kryakin.Orders127To159 \
  Kryakin.Orders160To182 \
  Kryakin.Orders183To201 \
  Kryakin.Orders202To216 \
  Kryakin.Orders217To229 \
  Kryakin.Orders230To240 \
  Kryakin.Orders241To249 \
  Kryakin.PackingProof \
  Kryakin.Through249 \
  Kryakin.LargeMean \
  Kryakin.LargeR \
  Kryakin.AllOrders
do
  echo "$(date +%H:%M:%S) $m"
  lake build --quiet "$m"
done
lake build
