/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Points.ClosedPoints
import FourierMukai.AlgebraicSpace.Points.Residual

/-!
# The solution of the second-tier comparator for [GL26]

Each statement of `Preprints/Spaces/GL26.lean`, proved by one application of the library's tagged
theorem: the solution module of `comparator/Spaces/GL26.json`.
-/

namespace GL26

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open RelativeFM.Spaces.Statements RelativeFM.Spaces.Points

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.8**, by `RelativeFM.Spaces.Points.ofHom_represents_of_mem_range`. -/
theorem lem_factor_residual_gerbes {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : AlgebraicSpaces B S hS} (t : fieldSpace hS hk σ ⟶ X)
    {p : Pts X} (hp : p ∈ Set.range (ptsMap t)) : (ofHom t).Represents p :=
  ofHom_represents_of_mem_range t hp

/-- **Remark 3.11**, by `RelativeFM.Spaces.Points.exists_isClosedPt_mem_closure`. -/
theorem rmk_topological_fact_for_stacks (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (q : Pts X) :
    ∃ p : Pts X, IsClosedPt p ∧ p ∈ closure ({q} : Set (Pts X)) :=
  exists_isClosedPt_mem_closure hZ hXqc hXqs q

end

end GL26
