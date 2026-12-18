import SphereTasks.Part4
import SphereTasks.Part7
import SphereWork.M729.Sound
import SphereWork.M729.Atlas

/-!
# Lemma 10.14, the two separated gaps

Source and license. The angular parametrization and the search for this
cover are based on @Phat-137's manuscript, §10.4.2 and Appendix D.8.1,
and the accompanying files under 论文全文/cert/mirror at
https://github.com/Phat-137/spherical-configuration-ecology-I/tree/c7d822174b75d0a6b5f76a475f8cb72caa0b5cf2/论文全文/cert/mirror
(angular.hpp, comparison.hpp, angles/narrow.cpp and angles/constants.py).
CC BY-NC 4.0, see LICENSE and NOTICE.md. For the local antiprism calculation
adapted from @rofmulc18k see the attribution in M729/Reference.lean.

Changes. The original narrow.tree was replayed separately. Here a new
binary cover uses the same seven coordinates and closed bisections.
The offline search tries several axes and moment directions, combines
supporting cuts into one vector of nonnegative integer coordinates per
power interval, and merges adjacent intervals when the two endpoints
share a common support. The checks below require no numerical library
or other external computation.

* Domain and Bisection cover the full ordered region. TrigProof and
  RootData certify the starting rotations and the half-width rotations.
  Arithmetic on a scale of 3000 times 2^40 is rounded down with explicit
  error bounds. All axes within a leaf share one seven-dimensional
  offset in [-1,1]^7.
* Faces retains the signs of both phase derivatives. Samples and
  Enumeration account for all 28 pairs, including the multiplicities
  needed for the edge exclusions. Height combines the five moments.
* Lookup checks reference upper bounds for 433 power intervals at 70
  grid heights each. Algebra checks a lower root witness for a dual
  norm and two affine inequalities. BandResult interpolates in height
  and reciprocal power, including zero reciprocal power. RowSound uses
  the same clipped height through the entire stream starting at five.
* Narrow recovers the seven real parameters without changing the labels
  or removing the endpoint where the horizontal deviation vanishes.
* Decode and Tree specify the bit streams. Each Chart module checks
  subtrees by kernel reduction. Atlas joins them at the initial box.
  Sound proves the implication from coverage to the original statement.

The new cover has 509537 nodes and depth 63. Of the 254769 leaves,
605 violate order, 5661 violate the edge bounds, 29988 meet all narrow
conditions, and 218515 use power comparisons (2339683 rows in total).
-/

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM729 (hM428 : M428) (hM429 : M429) (hM430 : M430) (hM431 : M431) (hM432 : M432) : M729 := by
  exact M729Work.conclusion hM428 hM429 hM430 hM431 hM432 M729Work.lookup_ok M729Work.atlas

end Sphere.Proofs
