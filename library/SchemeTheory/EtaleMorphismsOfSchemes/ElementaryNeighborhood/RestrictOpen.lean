/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/GlobalSectionsCompleteDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood

/-!
# Open subschemes of elementary étale neighbourhoods

An open subscheme of an elementary étale neighbourhood that contains the distinguished point is an
elementary étale neighbourhood.

## Main definitions

* `AlgebraicGeometry.EtaleNeighborhood.restrictOpen`: an open subscheme of an étale neighbourhood
  containing the distinguished point is again an étale neighbourhood of the same point of the base,
  via the composite structure morphism.

## Main results

* `AlgebraicGeometry.isIso_residueFieldMap_opens_comp`: an open subscheme of an elementary étale
  neighbourhood has the same residue field at the distinguished point as the base.
* `AlgebraicGeometry.EtaleNeighborhood.IsElementary.restrictOpen`: restricting an elementary étale
  neighbourhood to an open subscheme through its distinguished point leaves it elementary.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- An open subscheme of an elementary étale neighbourhood has the same residue field at the
distinguished point as the base. -/
theorem isIso_residueFieldMap_opens_comp {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (W : U.scheme.Opens) (p : W.toScheme) (hp : W.ι p = U.point) :
    IsIso ((W.ι ≫ U.toBase).residueFieldMap p) := by
  rw [Scheme.residueFieldMap_comp]
  exact IsIso.comp_isIso' ((U.toBase.isIso_residueFieldMap_congr hp).mpr
    ((U.isElementary_iff).mp hU)) inferInstance

namespace EtaleNeighborhood

variable {S : Scheme.{u}} {s : S}

/-- An open subscheme of an étale neighbourhood containing the distinguished point is again an étale
neighbourhood of the same point of the base, via the composite structure morphism. -/
def restrictOpen (U : EtaleNeighborhood S s) (W : U.scheme.Opens) (hW : U.point ∈ W) :
    EtaleNeighborhood S s where
  scheme := W.toScheme
  point := ⟨U.point, hW⟩
  toBase := W.ι ≫ U.toBase
  map_point := U.map_point

/-- The underlying scheme of `U.restrictOpen W hW` is the open subscheme `W`. -/
@[simp]
lemma restrictOpen_scheme (U : EtaleNeighborhood S s) (W : U.scheme.Opens) (hW : U.point ∈ W) :
    (U.restrictOpen W hW).scheme = W.toScheme := rfl

/-- The distinguished point of `U.restrictOpen W hW` is `U.point`, viewed as a point of `W`. -/
@[simp]
lemma restrictOpen_point (U : EtaleNeighborhood S s) (W : U.scheme.Opens) (hW : U.point ∈ W) :
    (U.restrictOpen W hW).point = ⟨U.point, hW⟩ := rfl

/-- The structure morphism of `U.restrictOpen W hW` is the inclusion of `W` followed by
`U.toBase`. -/
@[simp]
lemma restrictOpen_toBase (U : EtaleNeighborhood S s) (W : U.scheme.Opens) (hW : U.point ∈ W) :
    (U.restrictOpen W hW).toBase = W.ι ≫ U.toBase := rfl

/-- Restricting an elementary étale neighbourhood to an open subscheme through its distinguished
point leaves it elementary. -/
theorem IsElementary.restrictOpen {U : EtaleNeighborhood S s} (hU : U.IsElementary)
    (W : U.scheme.Opens) (hW : U.point ∈ W) : (U.restrictOpen W hW).IsElementary := by
  rw [isElementary_iff]
  exact isIso_residueFieldMap_opens_comp U hU W ⟨U.point, hW⟩ rfl

end EtaleNeighborhood

end AlgebraicGeometry
