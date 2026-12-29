/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/ExtensionByZeroCounitTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Localization.NatTransMapDerivedCategory
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived

/-!
# Transporting the counit compatibility of extension-by-zero base change to the derived level

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces, let `U` be an open subspace of `Y`
and let `U' = f^{-1}U`.  The underived base change isomorphism
`DCAG.Cohomology.ExtensionByZeroBaseChange.modulePullbackExtensionRestrictionIso` is pinned down
by the counits `j_!j^* ⟶ 𝟭`
(`DCAG.Cohomology.ExtensionByZeroBaseChange.modulePullbackExtensionRestrictionIso_hom_counit`).
This file carries that compatibility up to the unbounded homotopy category: the isomorphism
`DCAG.Cohomology.ExtensionByZeroBaseChangeDerived.extensionRestrictionHomotopyPullbackIso`
followed by the derived counit of `j_{U',!} ⊣ j_{U'}^*` is the degreewise pullback of the
homotopy-category counit of `j_{U,!} ⊣ j_U^*`.

## Main results

* `CategoryTheory.NatTrans.mapDerivedCategory_factorsh_hom`: the derived form of a
  transformation of exact functors agrees, on the image of `DerivedCategory.Qh`, with its
  homotopy-category form, read through `CategoryTheory.Functor.mapDerivedCategoryFactorsh`.

## Implementation notes

*Two forced coherence isomorphisms.*  The statement of the main result needs two canonical
isomorphisms that no reader would guess from the underived statement, both because the two
sides are otherwise not even composable.  First, `(G ⋙ F).mapDerivedCategory` is not definitionally
`G.mapDerivedCategory ⋙ F.mapDerivedCategory` — each is a separate lift through the localization —
which is why `DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso` exists at all;
`CategoryTheory.NatTrans.mapDerivedCategoryCompToId` is stated on the composite of the derived
functors while
`DCAG.Cohomology.ExtensionByZeroBaseChangeDerived.extensionRestrictionHomotopyPullbackIso` lands
on the derived functor of the composite, so that isomorphism mediates.  Second,
`CategoryTheory.NatTrans.mapHomotopyCategory` of a counit lands in
`(𝟭 _).mapHomotopyCategory _`, not in `𝟭 _`: the functor a `CategoryTheory.Quotient.lift` induces
is the identity on objects of the homotopy category but not on its morphisms, since an opaque
quotient morphism does not reduce, so `CategoryTheory.Functor.mapHomotopyCategoryIdIso` mediates
there.  Both are isomorphisms with no hypotheses, so a consumer can strip either one.

*Ten copies of one isomorphism.*  A comparison `(F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory
⋙ G.mapDerivedCategory` is absent from Mathlib and has been built ten times in this library.
Public: `library/Preliminaries/CohomologyOfSheaves/PerfectComplexes/Triangles.lean:123`,
`library/Preliminaries/CohomologyOnSites/ModulesOnACategory/CartesianObjects.lean:107`,
`library/Preliminaries/CohomologyOfSheaves/PushforwardClosedImmersion.lean:98`,
`StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperBaseChange/Basic.lean:170`, and the variant
`mapDerivedCategoryCompIsoOfNatIso` at
`StacksFrontier/CategoryTheory/Sites/Cohomology/ChaoticSite/DerivedChangeOfCoefficients.lean:181`.
Private: `StacksFrontier/Homology/DerivedComplete/CompleteRestrictScalarsEquivalence.lean:2136`,
`library/Preliminaries/MoreOnAlgebra/PseudoCoherent/Relative/Tower.lean:131`,
`library/Preliminaries/MoreOnAlgebra/PseudoCoherent/Relative/Localization.lean:348`,
`StacksFrontier/RingTheory/F6Sweep/LocalCohomologySupportSurjectivity.lean:766`,
`library/Preliminaries/MoreOnAlgebra/Dualizing/TrivialDuality.lean:381`.  The copy used here is the
one in
`PerfectComplexes/Triangles.lean`, which is forced rather than chosen:
`CategoryTheory.NatTrans.mapDerivedCategoryCompToId` is *defined* from it, so no other copy would
let `CategoryTheory.NatTrans.mapDerivedCategoryCompToId_app` apply.  It also costs no import, being
already in the closure of
`library/Preliminaries/Categories/Localization/NatTransMapDerivedCategory.lean`.

*Why the proofs are terms.*  `DerivedCategory.Qh` and `DerivedCategory.quotientCompQhIso` carry
`no_expose`, so `DerivedCategory.Qh.obj M` and `DerivedCategory.Q.obj M.as` are not interchangeable
even definitionally outside Mathlib, and a composite whose middle object is spelled two ways —
`(F.mapHomotopyCategory c ⋙ DerivedCategory.Qh).obj M` on one side and
`DerivedCategory.Qh.obj ((F.mapHomotopyCategory c).obj M)` on the other — is well typed but opaque
to `rw` and `simp`, whose matching runs below default transparency.  The chases below are therefore
`Eq.trans` and `congrArg` chains, where the conversion check runs at default transparency, and the
crossing between `DerivedCategory.Qh` and `DerivedCategory.Q` happens only through the
isomorphism `DerivedCategory.quotientCompQhIso`.  For the same reason an object of the homotopy
category is used as `M` with `M.as`, never destructured: destructuring replaces it by a
`CategoryTheory.Quotient` term, which leaves the goal ill-typed at `implicit` transparency and
stops `simp` outright.

## References

* [Stacks Project, Tag 00AB](https://stacks.math.columbia.edu/tag/00AB)
* [Stacks Project, Tag 08BU](https://stacks.math.columbia.edu/tag/08BU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology.ExtensionByZeroBaseChange
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-! ### The derived form of a transformation on the image of the homotopy category -/

/-- **The derived functor of `𝟭` is identified with `𝟭` by the homotopy-category comparison.**
On the image of `DerivedCategory.Qh` the isomorphism
`CategoryTheory.Functor.mapDerivedCategoryIdIso` is
`CategoryTheory.Functor.mapHomotopyCategoryIdIso` read through
`CategoryTheory.Functor.mapDerivedCategoryFactorsh`. -/
theorem Functor.mapDerivedCategoryIdIso_hom_app_Qh
    (M : HomotopyCategory C (ComplexShape.up ℤ)) :
    (Functor.mapDerivedCategoryIdIso C).hom.app (DerivedCategory.Qh.obj M) =
      (𝟭 C).mapDerivedCategoryFactorsh.hom.app M ≫
        DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryIdIso C (ComplexShape.up ℤ)).hom.app M) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  have h := ((Functor.mapDerivedCategoryIdIso C).hom.naturality
    ((DerivedCategory.quotientCompQhIso C).hom.app K))
  rw [← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app K)]
  dsimp at h ⊢
  rw [← h, Functor.mapDerivedCategoryIdIso_hom_app, Functor.mapDerivedCategoryFactorsh_hom_app]
  have hq : ((𝟭 C).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K ≫
      (Functor.mapHomotopyCategoryIdIso C (ComplexShape.up ℤ)).hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app K) :=
    Category.id_comp _
  simp only [Category.assoc, ← Functor.map_comp, hq,
    ← DerivedCategory.quotientCompQhIso_inv_naturality_assoc]
  simp

section

variable {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **The derived form of a transformation of exact functors is its homotopy-category form on the
image of `DerivedCategory.Qh`.**  Conjugating by
`CategoryTheory.Functor.mapDerivedCategoryFactorsh` turns
`CategoryTheory.NatTrans.mapDerivedCategory` at `DerivedCategory.Qh.obj M` into
`CategoryTheory.NatTrans.mapHomotopyCategory` at `M`. -/
theorem NatTrans.mapDerivedCategory_factorsh_hom (η : F ⟶ G)
    (M : HomotopyCategory C (ComplexShape.up ℤ)) :
    F.mapDerivedCategoryFactorsh.hom.app M ≫
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory η (ComplexShape.up ℤ)).app M) =
      (NatTrans.mapDerivedCategory η).app (DerivedCategory.Qh.obj M) ≫
        G.mapDerivedCategoryFactorsh.hom.app M := by
  have hid : ∀ {Z : DerivedCategory D} {W : HomotopyCategory D (ComplexShape.up ℤ)}
      (g : Z ⟶ DerivedCategory.Qh.obj W), g ≫ DerivedCategory.Qh.map (𝟙 W) = g :=
    fun g => (congrArg (fun t => g ≫ t) (DerivedCategory.Qh.map_id _)).trans (Category.comp_id g)
  have hfac : ∀ (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H],
      H.mapDerivedCategoryFactorsh.hom.app M =
        H.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) ≫
          H.mapDerivedCategoryFactors.hom.app M.as ≫
            (DerivedCategory.quotientCompQhIso D).inv.app
              ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M.as) :=
    fun H =>
    (H.mapDerivedCategoryFactorsh_hom_app M.as).trans
      (congrArg (fun t =>
          H.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) ≫
            H.mapDerivedCategoryFactors.hom.app M.as ≫ t)
        (hid ((DerivedCategory.quotientCompQhIso D).inv.app _)))
  have hF := hfac F
  have hG := hfac G
  have hq := DerivedCategory.quotientCompQhIso_inv_naturality
    ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app M.as)
  have hη := NatTrans.mapDerivedCategory_app_Qh_comp η M
  have key₁ : F.mapDerivedCategoryFactorsh.hom.app M ≫
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory η (ComplexShape.up ℤ)).app M) =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) ≫
        F.mapDerivedCategoryFactors.hom.app M.as ≫
          DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app M.as) ≫
          (DerivedCategory.quotientCompQhIso D).inv.app
            ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M.as) :=
    (congrArg (fun t => t ≫ DerivedCategory.Qh.map
        ((NatTrans.mapHomotopyCategory η (ComplexShape.up ℤ)).app M)) hF).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun t =>
            F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) ≫ t)
            (Category.assoc _ _ _)).trans
          (congrArg (fun t =>
            F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) ≫
              F.mapDerivedCategoryFactors.hom.app M.as ≫ t) hq.symm)))
  have key₂ : (NatTrans.mapDerivedCategory η).app (DerivedCategory.Qh.obj M) ≫
        G.mapDerivedCategoryFactorsh.hom.app M =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) ≫
        F.mapDerivedCategoryFactors.hom.app M.as ≫
          DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app M.as) ≫
          (DerivedCategory.quotientCompQhIso D).inv.app
            ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M.as) :=
    (congrArg (fun t =>
        (NatTrans.mapDerivedCategory η).app (DerivedCategory.Qh.obj M) ≫ t) hG).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ (G.mapDerivedCategoryFactors.hom.app M.as ≫
              (DerivedCategory.quotientCompQhIso D).inv.app
                ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M.as))) hη).trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun t =>
              F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) ≫ t)
              ((Category.assoc _ _ _).trans
                (congrArg (fun t => F.mapDerivedCategoryFactors.hom.app M.as ≫ t)
                  ((Category.assoc _ _ _).trans
                    (congrArg (fun t => DerivedCategory.Q.map
                        ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app M.as) ≫ t)
                      (Iso.inv_hom_id_app_assoc G.mapDerivedCategoryFactors M.as _)))))))))
  exact key₁.trans key₂.symm

end

end CategoryTheory

universe u

end
