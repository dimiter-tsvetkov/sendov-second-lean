#!/bin/sh
# Builds Theorem 2. Three files of whitney-lean need much memory (up to 11 GB), so they are
# built one after another and not at the same time.
set -e
cd "$(dirname "$0")"
for m in Kryakin.Finite Kryakin.ThirtyOneToFifty Kryakin.TwentyFiveToThirty; do
  lake build "$m"
done
lake build
