/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisTag.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisComparisonStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact

/-!
# The Mayer–Vietoris sequence of an elementary distinguished square

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces with intersection `P
= U ×_X V`, and write `j_!` for the extension by zero along an étale morphism `j`.  For every
`𝒪_X`-module `F` the sequence `0 → j_{P!}(F|_P) → j_{U!}(F|_U) ⊕ j_{V!}(F|_V) → F → 0` is exact, and
for `E` in `D(𝒪_X)` there is a distinguished triangle of this form.

## Main results

* `shortExact_edsShriekMayerVietoris`: the short exact sequence.
* `mayerVietoris_shortExact_and_mem_distTriang`: the sequence and the triangle.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 08GP, 08GV
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

section Sheafify

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Presheaves of abelian groups on the small étale ringed site of an algebraic space have a
sheafification. -/
theorem smallEtaleRingedSite_hasSheafify_addCommGrpCat (Z : AlgebraicSpaces B S hS) :
    HasSheafify (smallEtaleRingedSite B S hS Z.1 Z.2).J AddCommGrpCat.{u} := by
  change HasSheafify (SmallEtale.topology B S hS Z.1) AddCommGrpCat.{u}
  infer_instance

/-- A morphism of presheaves of abelian groups on the small étale ringed site of an algebraic space
becomes an isomorphism of sheaves if and only if it is locally bijective. -/
theorem smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat (Z : AlgebraicSpaces B S hS) :
    (smallEtaleRingedSite B S hS Z.1 Z.2).J.WEqualsLocallyBijective AddCommGrpCat.{u} := by
  change (SmallEtale.topology B S hS Z.1).WEqualsLocallyBijective AddCommGrpCat.{u}
  infer_instance

end Sheafify

section General

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq))
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square with intersection `P = U ×_X V`.  For
every `𝒪_X`-module `F` the sequence `0 → j_{P!}(F|_P) → j_{U!}(F|_U) ⊕ j_{V!}(F|_V) → F → 0` is
exact, for every choice of the extensions by zero. -/
theorem shortExact_edsShriekMayerVietoris (F : Modules.{u, u} B S hS W.1 W.2) :
    (ShortComplex.mayerVietoris
      ((edsShriekOpenComparison B S hS hsq adjU adjP).app F)
      ((edsShriekEtaleComparison B S hS hsq adjV adjP).app F)
      (adjU.counit.app F) (adjV.counit.app F)
      (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP F)).ShortExact :=
  shortExact_edsShriekMayerVietoris_of_stalks B S hS hsq adjU adjV adjP F
    (fun x hx ↦ isIso_edsModuleStalk_edsShriekEtaleComparison_of_mem B S hS hsq adjV adjP F x hx)
    (fun x hx ↦ isIso_edsModuleStalk_edsOpen_counit_of_mem B S hS hsq adjU F x hx)
    (fun x hx ↦ isZero_edsModuleStalk_edsInter_shriek_of_notMem B S hS hsq adjP F x hx)
    (fun x hx ↦ isZero_edsModuleStalk_edsOpen_shriek_of_notMem B S hS hsq adjU F x hx)
    (fun x hx ↦ isIso_edsModuleStalk_edsEtale_counit_of_notMem B S hS hsq adjV F x hx)

end General

section Tag

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square with intersection `P = U ×_X V`.  For
every `𝒪_X`-module `F` the sequence `0 → j_{P!}(F|_P) → j_{U!}(F|_U) ⊕ j_{V!}(F|_V) → F → 0` is
exact, and for every `E` in `D(𝒪_X)` the triangle `j_{P!}(E|_P) → j_{U!}(E|_U) ⊕ j_{V!}(E|_V) → E →
j_{P!}(E|_P)[1]` is distinguished. -/
@[stacks 08GV]
theorem mayerVietoris_shortExact_and_mem_distTriang :
    (∀ F : Modules.{u, u} B S hS W.1 W.2,
        (ShortComplex.mayerVietoris
          ((edsShriekOpenComparison B S hS hsq
              (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
                (isEtale_edsOpenHom B S hS hsq))
              (etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
                (isEtale_edsInterHom B S hS hsq))).app F)
          ((edsShriekEtaleComparison B S hS hsq
              (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
                (isEtale_edsEtaleHom B S hS hsq))
              (etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
                (isEtale_edsInterHom B S hS hsq))).app F)
          ((etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
            (isEtale_edsOpenHom B S hS hsq)).counit.app F)
          ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
            (isEtale_edsEtaleHom B S hS hsq)).counit.app F)
          (zero_edsShriekMayerVietoris B S hS hsq
            (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
              (isEtale_edsOpenHom B S hS hsq))
            (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
              (isEtale_edsEtaleHom B S hS hsq))
            (etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
              (isEtale_edsInterHom B S hS hsq)) F)).ShortExact) ∧
      ∀ E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2),
        ∃ δ, Triangle.mk
            (biprod.lift
              ((NatTrans.mapDerivedCategory
                (edsShriekOpenComparison B S hS hsq
                  (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
                    (isEtale_edsOpenHom B S hS hsq))
                  (etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
                    (isEtale_edsInterHom B S hS hsq)))).app E)
              (-((NatTrans.mapDerivedCategory
                (edsShriekEtaleComparison B S hS hsq
                  (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
                    (isEtale_edsEtaleHom B S hS hsq))
                  (etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
                    (isEtale_edsInterHom B S hS hsq)))).app E)))
            (biprod.desc
                ((NatTrans.mapDerivedCategory
                  (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
                    (isEtale_edsOpenHom B S hS hsq)).counit).app E)
                ((NatTrans.mapDerivedCategory
                  (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
                    (isEtale_edsEtaleHom B S hS hsq)).counit).app E) ≫
              (Functor.mapDerivedCategoryIdIso
                (Modules.{u, u} B S hS W.1 W.2)).hom.app E) δ ∈
          distTriang (DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) := by
  have h := fun F : Modules.{u, u} B S hS W.1 W.2 ↦
    shortExact_edsShriekMayerVietoris B S hS hsq
      (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq))
      (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq))
      (etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq)) F
  exact ⟨h, fun E ↦ mem_distTriang_mayerVietoris B S hS hsq _ _ _ _ _ h E⟩

end Tag

end AlgebraicGeometry.Space

end
