/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CoordinateAlgebraComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Descent.Module.CechComplexAndAmitsur
public import SchemeTheory.Descent.Sites.Cohomology.Cech.CoproductRefinement
public import SchemeTheory.Descent.Module.CechAmitsurComparison
public import SchemeTheory.TopologiesOnSchemes.AffineSliceAlgebraAdjunction
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleBaseChangeNaturality

/-!
# Two forms of the coordinate algebra over an affine object

Let `S` be a scheme and `U` an object of `Over S` with `U.left` affine. The coordinate ring of an
object over `U`, as an algebra over the lifted ring `Γ(U.left, 𝒪)`, is the value of
`DCAG.Sites.gammaAlg`, whose structure map is `Γ` of the structure morphism, and of
`AlgebraicGeometry.overAffineAlgΓ`, the left adjoint of `Spec`. The two structure maps agree by the
triangle identity of `Γ ⊣ Spec`.

## Main definitions

* `AlgebraicGeometry.gammaAlgIsoOverAffineAlgΓ`: the two functors are isomorphic.
* `AlgebraicGeometry.powerSectionsAmitsurCoefficientsIso`: so are the Amitsur coefficients of a
  module along the powers of an object over `U`.

## References

* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Sites

universe u m

namespace AlgebraicGeometry

variable {S : Scheme.{u}} (U : Over S) [IsAffine U.left]

/-- The composite `ULift Γ(U.left, 𝒪) ⟶ Γ(Spec (ULift Γ(U.left, 𝒪)), 𝒪) ⟶ Γ(U.left, 𝒪)` is the
universe-lift isomorphism. -/
theorem ΓSpecIso_inv_comp_Γ_map_specOverAffineBaseRingIso_inv :
    (Scheme.ΓSpecIso (overAffineBaseRing U)).inv ≫
        Scheme.Γ.map (specOverAffineBaseRingIso U).inv.op =
      uliftHom Γ(U.left, ⊤) := by
  simp [specOverAffineBaseRingIso, Scheme.isoSpec, uliftHom, uliftCommRingCatIso]

/-- The coordinate rings of the objects over `U`, as rings under the lifted ring `Γ(U.left, 𝒪)`,
read through the adjunction `Γ ⊣ Spec`. An abbreviation, so that the values of the composite are
seen. -/
abbrev overAffineUnder : (Over U)ᵒᵖ ⥤ Under (overAffineBaseRing U) :=
  ((Over.iteratedSliceEquiv U).functor ⋙
    (Over.mapIso (specOverAffineBaseRingIso U)).inverse ⋙
      Over.post Scheme.Γ.rightOp ⋙
        Over.map (Scheme.ΓSpecIso (overAffineBaseRing U)).inv.op ⋙
          (Over.opEquivOpUnder (overAffineBaseRing U)).functor).leftOp

/-- The two structure maps of the coordinate ring of an object over `U` agree. -/
theorem gammaUnder_hom_eq (Z : (Over U)ᵒᵖ) :
    ((gammaUnder S (𝟭 (Over S)) U ⋙ Under.map (uliftHom Γ(U.left, ⊤))).obj Z).hom =
      ((overAffineUnder U).obj Z).hom := by
  change uliftHom Γ(U.left, ⊤) ≫ Scheme.Hom.appTop (Z.unop.hom.left) =
    (Scheme.ΓSpecIso (overAffineBaseRing U)).inv ≫
      Scheme.Hom.appTop (Z.unop.hom.left ≫ (specOverAffineBaseRingIso U).inv)
  rw [← Scheme.Γ_map_op (Over.Hom.left (unop Z).hom),
    ← Scheme.Γ_map_op (Over.Hom.left (unop Z).hom ≫ (specOverAffineBaseRingIso U).inv),
    op_comp, Scheme.Γ.map_comp]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Scheme.Γ.map (Over.Hom.left (unop Z).hom).op)
      (ΓSpecIso_inv_comp_Γ_map_specOverAffineBaseRingIso_inv U))).symm

/-- The two functors into rings under the lifted ring `Γ(U.left, 𝒪)` are isomorphic. -/
def gammaUnderIsoOverAffineUnder :
    gammaUnder S (𝟭 (Over S)) U ⋙ Under.map (uliftHom Γ(U.left, ⊤)) ≅ overAffineUnder U :=
  NatIso.ofComponents
    (fun Z ↦ Under.isoMk (Iso.refl _) ((Category.comp_id _).trans (gammaUnder_hom_eq U Z)))
    (by intro X Y f; ext; rfl)

/-- The two coordinate-algebra functors are isomorphic. -/
def gammaAlgIsoOverAffineAlgΓ :
    gammaAlg S (𝟭 (Over S)) U ≅ (overAffineAlgΓ U).leftOp :=
  Functor.isoWhiskerRight (gammaUnderIsoOverAffineUnder U)
    (commAlgCatEquivUnder (overAffineBaseRing U)).inverse

/-- The Amitsur coefficients of `M` along the powers of `Y` do not depend on the form of the
coordinate algebra. -/
def powerSectionsAmitsurCoefficientsIso (Y : Over U) (M : Type m) [AddCommGroup M]
    [Module (Γ(U.left, ⊤) : Type u) M] :
    DCAG.CechSite.powerSections Y (gammaAlg S (𝟭 (Over S)) U) ⋙
        DCAG.Descent.amitsurCoefficients.{u, u, m} (Γ(U.left, ⊤) : Type u) M ≅
      DCAG.CechSite.powerSections Y ((overAffineAlgΓ U).leftOp) ⋙
        DCAG.Descent.amitsurCoefficients.{u, u, m} (Γ(U.left, ⊤) : Type u) M :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (cechNerveTerminalFrom Y).rightOp (gammaAlgIsoOverAffineAlgΓ U))
    (DCAG.Descent.amitsurCoefficients.{u, u, m} (Γ(U.left, ⊤) : Type u) M)

end AlgebraicGeometry
