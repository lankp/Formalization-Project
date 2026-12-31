/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjInclusionTwist/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.TwistIso

/-!
# The canonical isomorphism of twists for an inclusion of affine opens

For affine opens `U ⊆ V` of the base of a quasi-coherent graded algebra, the pullback of the `n`-th
twist along the morphism of the homogeneous spectra over `U` and `V` is canonically isomorphic to
the `n`-th twist [Stacks, Tag 01NO]. The isomorphism is a composite of six; its underlying morphism
is the composite of their underlying morphisms.

## Main definitions

* `projInclusionTwistIso`: the canonical isomorphism on the `n`-th twist.
* `projInclusionTwistMap`: its underlying morphism.

## Main results

* `projInclusionTwistMap_eq`, `projInclusionTwistMap_eq_split`: the morphism as a composite of six
  morphisms, with two ways to put the brackets.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.RelativeProj DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.ProjInclusionTwist

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj

universe u

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### The six factors -/

/-- The first factor: `projInclusionMap` is a composite. -/
abbrev twistFactor₁ (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (n : ℤ) :=
  ((Scheme.Modules.pullbackCongr (projInclusionMap_eq_comp A U V h hU hV)).app
    (twistingSheaf (A.grading V) n)).symm

/-- The second factor: the pullback along a composite. -/
abbrev twistFactor₂ (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (n : ℤ) :=
  ((Scheme.Modules.pullbackComp (projInclusionTopSection A U V h hU hV)
    (projMapData (A.grading V) (A.grading U) (A.res h)).hom).app
      (twistingSheaf (A.grading V) n)).symm

/-- The third factor: the pullback of the twist map of the graded homomorphism. -/
abbrev twistFactor₃ (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (n : ℤ) :=
  (Scheme.Modules.pullback (projInclusionTopSection A U V h hU hV)).mapIso
    (@asIso _ _ _ _ ((projMapData (A.grading V) (A.grading U) (A.res h)).twistMap n)
      (DCAG.AlgebraicGeometry.TwistBaseChange.isIso_projMapData_twistMap_res_of_le_opens
        A.toGradedAlgebra (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h n))

/-- The fourth factor: the pullback along the inclusion of the domain of the morphism. -/
abbrev twistFactor₄ (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (n : ℤ) :=
  ((Scheme.Modules.pullbackComp (projInclusionTopSection A U V h hU hV)
    (mapDomain (A.grading V) (A.grading U) (A.res h)).ι).symm.app
      (twistingSheaf (A.grading U) n)).symm

/-- The fifth factor: the composite of the section and the inclusion is the identity. -/
abbrev twistFactor₅ (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (n : ℤ) :=
  (Scheme.Modules.pullbackCongr (projInclusionTopSection_ι A U V h hU hV)).app
    (twistingSheaf (A.grading U) n)

/-- The sixth factor: the pullback along the identity. -/
abbrev twistFactor₆ (U : S.Opens) (n : ℤ) :=
  (Scheme.Modules.pullbackId (AlgebraicGeometry.Proj (A.grading U))).app
    (twistingSheaf (A.grading U) n)

/-- The canonical isomorphism of the pullback of the `n`-th twist along `projInclusionMap` with the
`n`-th twist [Stacks, Tag 01NO]. -/
def projInclusionTwistIso (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (n : ℤ) :
    (Scheme.Modules.pullback (projInclusionMap A U V h hU hV)).obj
        (twistingSheaf (A.grading V) n) ≅
      twistingSheaf (A.grading U) n :=
  twistFactor₁ A U V h hU hV n ≪≫ twistFactor₂ A U V h hU hV n ≪≫
    twistFactor₃ A U V h hU hV n ≪≫ twistFactor₄ A U V h hU hV n ≪≫
      twistFactor₅ A U V h hU hV n ≪≫ twistFactor₆ A U n

/-- The underlying morphism of `projInclusionTwistIso`. -/
def projInclusionTwistMap (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (n : ℤ) :
    (Scheme.Modules.pullback (projInclusionMap A U V h hU hV)).obj
        (twistingSheaf (A.grading V) n) ⟶
      twistingSheaf (A.grading U) n :=
  (projInclusionTwistIso A U V h hU hV n).hom

/-- The underlying morphism of the canonical isomorphism is the comparison map. -/
theorem projInclusionTwistIso_hom (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (n : ℤ) :
    (projInclusionTwistIso A U V h hU hV n).hom = projInclusionTwistMap A U V h hU hV n :=
  rfl

/-! ### The underlying morphism -/

section General

variable {C : Type*} [Category C]

/-- The underlying morphism of a composite of six isomorphisms. -/
theorem trans₆_hom {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : C} (a₁ : X₀ ≅ X₁) (a₂ : X₁ ≅ X₂)
    (a₃ : X₂ ≅ X₃) (a₄ : X₃ ≅ X₄) (a₅ : X₄ ≅ X₅) (a₆ : X₅ ≅ X₆) :
    (a₁ ≪≫ a₂ ≪≫ a₃ ≪≫ a₄ ≪≫ a₅ ≪≫ a₆).hom =
      a₁.hom ≫ a₂.hom ≫ a₃.hom ≫ a₄.hom ≫ a₅.hom ≫ a₆.hom :=
  rfl

/-- Composites of equal morphisms are equal. -/
theorem comp_congr {X Y Z : C} {a a' : X ⟶ Y} {b b' : Y ⟶ Z} (ha : a = a')
    (hb : b = b') : a ≫ b = a' ≫ b' :=
  (congrArg (fun z ↦ z ≫ b) ha).trans (congrArg (fun z ↦ a' ≫ z) hb)

end General

variable (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (n : ℤ)

/-- The underlying morphism of the first factor. -/
theorem twistFactor₁_hom : (twistFactor₁ A U V h hU hV n).hom =
    (Scheme.Modules.pullbackCongr (projInclusionMap_eq_comp A U V h hU hV)).inv.app
      (twistingSheaf (A.grading V) n) :=
  (Iso.symm_hom _).trans (Iso.app_inv _ _)

/-- The underlying morphism of the second factor. -/
theorem twistFactor₂_hom : (twistFactor₂ A U V h hU hV n).hom =
    (Scheme.Modules.pullbackComp (projInclusionTopSection A U V h hU hV)
      (projMapData (A.grading V) (A.grading U) (A.res h)).hom).inv.app
        (twistingSheaf (A.grading V) n) :=
  (Iso.symm_hom _).trans (Iso.app_inv _ _)

/-- The underlying morphism of the third factor. -/
theorem twistFactor₃_hom : (twistFactor₃ A U V h hU hV n).hom =
    (Scheme.Modules.pullback (projInclusionTopSection A U V h hU hV)).map
      ((projMapData (A.grading V) (A.grading U) (A.res h)).twistMap n) :=
  Functor.mapIso_hom _ _

/-- The underlying morphism of the fourth factor. -/
theorem twistFactor₄_hom : (twistFactor₄ A U V h hU hV n).hom =
    (Scheme.Modules.pullbackComp (projInclusionTopSection A U V h hU hV)
      (mapDomain (A.grading V) (A.grading U) (A.res h)).ι).hom.app
        (twistingSheaf (A.grading U) n) :=
  (Iso.symm_hom _).trans (Iso.app_inv _ _)

/-- The underlying morphism of the fifth factor. -/
theorem twistFactor₅_hom : (twistFactor₅ A U V h hU hV n).hom =
    (Scheme.Modules.pullbackCongr (projInclusionTopSection_ι A U V h hU hV)).hom.app
      (twistingSheaf (A.grading U) n) :=
  Iso.app_hom _ _

/-- The underlying morphism of the sixth factor. -/
theorem twistFactor₆_hom : (twistFactor₆ A U n).hom =
    (Scheme.Modules.pullbackId (AlgebraicGeometry.Proj (A.grading U))).hom.app
      (twistingSheaf (A.grading U) n) :=
  Iso.app_hom _ _

/-- The comparison map is the composite of six morphisms. -/
theorem projInclusionTwistMap_eq : projInclusionTwistMap A U V h hU hV n =
    (Scheme.Modules.pullbackCongr (projInclusionMap_eq_comp A U V h hU hV)).inv.app
      (twistingSheaf (A.grading V) n) ≫
    (Scheme.Modules.pullbackComp (projInclusionTopSection A U V h hU hV)
        (projMapData (A.grading V) (A.grading U) (A.res h)).hom).inv.app
      (twistingSheaf (A.grading V) n) ≫
    (Scheme.Modules.pullback (projInclusionTopSection A U V h hU hV)).map
      ((projMapData (A.grading V) (A.grading U) (A.res h)).twistMap n) ≫
    (Scheme.Modules.pullbackComp (projInclusionTopSection A U V h hU hV)
        (mapDomain (A.grading V) (A.grading U) (A.res h)).ι).hom.app
      (twistingSheaf (A.grading U) n) ≫
    (Scheme.Modules.pullbackCongr (projInclusionTopSection_ι A U V h hU hV)).hom.app
      (twistingSheaf (A.grading U) n) ≫
    (Scheme.Modules.pullbackId
      (AlgebraicGeometry.Proj (A.grading U))).hom.app (twistingSheaf (A.grading U) n) :=
  (trans₆_hom (twistFactor₁ A U V h hU hV n) (twistFactor₂ A U V h hU hV n)
      (twistFactor₃ A U V h hU hV n) (twistFactor₄ A U V h hU hV n)
      (twistFactor₅ A U V h hU hV n) (twistFactor₆ A U n)).trans
    (comp_congr (twistFactor₁_hom A U V h hU hV n)
      (comp_congr (twistFactor₂_hom A U V h hU hV n)
        (comp_congr (twistFactor₃_hom A U V h hU hV n)
          (comp_congr (twistFactor₄_hom A U V h hU hV n)
            (comp_congr (twistFactor₅_hom A U V h hU hV n)
              (twistFactor₆_hom A U n))))))

/-- The comparison map is the composite of six morphisms, the first three and the last three in
brackets. -/
theorem projInclusionTwistMap_eq_split : projInclusionTwistMap A U V h hU hV n =
    ((Scheme.Modules.pullbackCongr (projInclusionMap_eq_comp A U V h hU hV)).inv.app
        (twistingSheaf (A.grading V) n) ≫
      (Scheme.Modules.pullbackComp (projInclusionTopSection A U V h hU hV)
          (projMapData (A.grading V) (A.grading U) (A.res h)).hom).inv.app
        (twistingSheaf (A.grading V) n) ≫
      (Scheme.Modules.pullback (projInclusionTopSection A U V h hU hV)).map
        ((projMapData (A.grading V) (A.grading U) (A.res h)).twistMap n)) ≫
    ((Scheme.Modules.pullbackComp (projInclusionTopSection A U V h hU hV)
          (mapDomain (A.grading V) (A.grading U) (A.res h)).ι).hom.app
        (twistingSheaf (A.grading U) n) ≫
      (Scheme.Modules.pullbackCongr (projInclusionTopSection_ι A U V h hU hV)).hom.app
        (twistingSheaf (A.grading U) n) ≫
      (Scheme.Modules.pullbackId
        (AlgebraicGeometry.Proj (A.grading U))).hom.app (twistingSheaf (A.grading U) n)) :=
  (projInclusionTwistMap_eq A U V h hU hV n).trans (by simp only [Category.assoc])

end DCAG.AlgebraicGeometry.ProjInclusionTwist

end
