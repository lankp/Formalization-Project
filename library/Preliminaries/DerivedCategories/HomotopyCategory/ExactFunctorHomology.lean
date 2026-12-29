/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/ExactFunctorHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Homology of complexes under an exact functor

An exact additive functor `E : A ⥤ B` between abelian categories commutes with the homology
of cochain complexes. This file records that comparison in the forms used downstream: on
`HomologicalComplex`, on the homotopy category, and after inverting quasi-isomorphisms.

The comparison on the homotopy category is obtained from the one on complexes by the universal
property of the localization `HomotopyCategory.quotient`, so `quotHomologyIso` — the version
before descending along that quotient — is kept available: it is the form in which a statement
about the comparison can be checked, since a natural transformation out of a localization is
determined by its restriction along the localization functor.

## Main definitions

* `DCAG.Homology.mapHomotopyCategoryIso`: an isomorphism of additive functors induces an
  isomorphism of the induced functors on homotopy categories.
* `DCAG.Homology.exactHomologyIso`: an exact functor commutes with the homology functor on
  cochain complexes.
* `DCAG.Homology.derivedHomologyIso`: the same comparison on the derived category.
* `DCAG.Homology.quotHomologyIso`: the same comparison, restricted along
  `HomotopyCategory.quotient`.
* `DCAG.Homology.homotopyHomologyIso`: the comparison on homotopy categories.
* `DCAG.Homology.derivedSourceIso`: for an additive `F : A ⥤ P` and an exact `E : P ⥤ G`,
  the comparison between the homology in degree `q` of the complex of `F`-images, evaluated
  through `E`, and the homology of the complex of `F ⋙ E`-images.
* `DCAG.Homology.mapDerivedCategoryIdIso`: the identity functor induces the identity functor on
  the unbounded derived category.

## Main results

* `DCAG.Homology.mapHomologyIso_homologyπ`: **the comparison of the homology of a short
  complex with the homology of its image carries the class of a cycle to the class of that
  cycle**, the two cycle objects being identified by `ShortComplex.mapCyclesIso`.
* `DCAG.Homology.exactHomologyIso_hom_app_homologyπ` and
  `DCAG.Homology.map_homologyπ_exactHomologyIso_inv_app`: the same for a complex, which is
  the compatibility of `exactHomologyIso` with `HomologicalComplex.homologyπ`.

## Implementation notes

`derivedSourceIso` is the comparison of the *sources* of two right derived functors; it is
stated on homotopy categories rather than on derived categories because that is where the
universal property of the right derived functor consumes it.

The compatibility of the comparison with the class of a cycle is proved by identifying both
`ShortComplex.mapCyclesIso` and `ShortComplex.mapHomologyIso` with the comparisons attached to
the chosen left homology data of `S`, where it is
`ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom`. The chain is written in term
mode: `ShortComplex.LeftHomologyData.map` is a definition produced by a tactic block, so a goal
mentioning both `(h.map F).H` and `F.obj h.H` is not type-correct at the transparency a rewrite
uses, and only `exact` sees the two as the same object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Homology

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]

/-- An isomorphism of additive functors induces an isomorphism on homotopy categories. -/
public def mapHomotopyCategoryIso [Preadditive A] [Preadditive B] {F G : A ⥤ B}
    [F.Additive] [G.Additive] (e : F ≅ G) (c : ComplexShape ℤ) :
    F.mapHomotopyCategory c ≅ G.mapHomotopyCategory c where
  hom := NatTrans.mapHomotopyCategory e.hom c
  inv := NatTrans.mapHomotopyCategory e.inv c
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, e.hom_inv_id, NatTrans.mapHomotopyCategory_id]
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, e.inv_hom_id, NatTrans.mapHomotopyCategory_id]

/-- The isomorphism on homotopy categories induced by `F ⋙ G ≅ H`, followed by the one induced
by `H ≅ H'`, is the one induced by the composite `F ⋙ G ≅ H'`. -/
public theorem mapHomotopyCategoryCompIso_trans_mapHomotopyCategoryIso {C : Type u₃}
    [Category.{v₃} C] [Preadditive A] [Preadditive B] [Preadditive C] {F : A ⥤ B} {G : B ⥤ C}
    {H H' : A ⥤ C} [F.Additive] [G.Additive] [H.Additive] [H'.Additive] (e₁ : F ⋙ G ≅ H)
    (e₂ : H ≅ H') (c : ComplexShape ℤ) :
    Functor.mapHomotopyCategoryCompIso e₁ c ≪≫ mapHomotopyCategoryIso e₂ c =
      Functor.mapHomotopyCategoryCompIso (e₁ ≪≫ e₂) c := by
  refine Iso.ext (NatTrans.ext (funext fun K => ?_))
  rcases K with ⟨K⟩
  change (HomotopyCategory.quotient C c).map
      ((Functor.mapHomologicalComplexCompIso e₁ c).hom.app K) ≫
      (HomotopyCategory.quotient C c).map ((NatTrans.mapHomologicalComplex e₂.hom c).app K) =
    (HomotopyCategory.quotient C c).map
      ((Functor.mapHomologicalComplexCompIso (e₁ ≪≫ e₂) c).hom.app K)
  rw [← Functor.map_comp]
  congr 1

section Cycles

variable [Limits.HasZeroMorphisms A] [Limits.HasZeroMorphisms B]

/-- **The comparison of the homology of a short complex with the homology of its image under a
functor preserving its left homology is compatible with the projection from cycles.** The class
of a cycle of the image is the image of the class of that cycle.

Mathlib has the two naturality statements of `ShortComplex.mapHomologyIso` in the short complex
and the two characterisations of `ShortComplex.mapCyclesIso` by the inclusion of cycles, but not
this compatibility of the two comparisons with `ShortComplex.homologyπ`; everything used in the
proof is the identification of both comparisons with the ones attached to the chosen left
homology data of `S`. -/
public theorem mapHomologyIso_homologyπ (S : ShortComplex A) (F : A ⥤ B)
    [F.PreservesZeroMorphisms] [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  have hce : S.leftHomologyData.cyclesIso = Iso.refl S.cycles :=
    Iso.ext (ShortComplex.cyclesMap'_id _)
  have hci : S.leftHomologyData.cyclesIso.inv = 𝟙 S.cycles := congrArg (fun e => e.inv) hce
  have h2 : S.leftHomologyData.π ≫ S.leftHomologyData.homologyIso.inv = S.homologyπ := by
    rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv, hci]
    exact Category.id_comp _
  calc (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom
      = (S.map F).homologyπ ≫ (S.leftHomologyData.map F).homologyIso.hom ≫
          F.map S.leftHomologyData.homologyIso.inv :=
        congrArg (fun z => (S.map F).homologyπ ≫ z)
          (congrArg (fun e => e.hom) (S.leftHomologyData.mapHomologyIso_eq F))
    _ = ((S.map F).homologyπ ≫ (S.leftHomologyData.map F).homologyIso.hom) ≫
          F.map S.leftHomologyData.homologyIso.inv := (Category.assoc _ _ _).symm
    _ = ((S.mapCyclesIso F).hom ≫ (S.leftHomologyData.map F).π) ≫
          F.map S.leftHomologyData.homologyIso.inv :=
        congrArg (fun z => z ≫ F.map S.leftHomologyData.homologyIso.inv)
          (ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom _
            (S.leftHomologyData.map F))
    _ = (S.mapCyclesIso F).hom ≫ (S.leftHomologyData.map F).π ≫
          F.map S.leftHomologyData.homologyIso.inv := Category.assoc _ _ _
    _ = (S.mapCyclesIso F).hom ≫ F.map S.leftHomologyData.π ≫
          F.map S.leftHomologyData.homologyIso.inv :=
        congrArg (fun z => (S.mapCyclesIso F).hom ≫ z ≫
            F.map S.leftHomologyData.homologyIso.inv)
          (ShortComplex.LeftHomologyData.map_π S.leftHomologyData F)
    _ = (S.mapCyclesIso F).hom ≫
          F.map (S.leftHomologyData.π ≫ S.leftHomologyData.homologyIso.inv) :=
        congrArg (fun z => (S.mapCyclesIso F).hom ≫ z) (F.map_comp _ _).symm
    _ = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ :=
        congrArg (fun z => (S.mapCyclesIso F).hom ≫ F.map z) h2

end Cycles

section Abelian

variable [Abelian A] [Abelian B] (E : A ⥤ B) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (n : ℤ)

/-- An exact functor commutes canonically with homology of complexes. -/
public def exactHomologyIso :
    E.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso E) (fun φ =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n).map φ) E)

/-- **The comparison is compatible with the class of a cocycle.** For a complex `K`, the class
of a degree-`n` cocycle of the complex of `E`-images is carried by the comparison to the image
of the class of that cocycle, the two cycle objects being identified by
`ShortComplex.mapCyclesIso` of the degree-`n` short complex of `K`.

This is the statement `DCAG.Homology.exactHomologyIso` had no compatibility with
`HomologicalComplex.homologyπ`; it is `mapHomologyIso_homologyπ` at `S = K.sc n`, the cycles and
the homology of a complex in degree `n` being those of that short complex. -/
public theorem exactHomologyIso_hom_app_homologyπ (K : CochainComplex A ℤ) :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ n ≫
        (exactHomologyIso E n).hom.app K =
      ((K.sc n).mapCyclesIso E).hom ≫ E.map (K.homologyπ n) :=
  mapHomologyIso_homologyπ (K.sc n) E

/-- **The inverse comparison is compatible with the class of a cocycle**, which is the form a
consumer holding a section of the restricted cohomology sheaf uses: the image of the class of a
cocycle is the class of the corresponding cocycle of the complex of `E`-images. -/
public theorem map_homologyπ_exactHomologyIso_inv_app (K : CochainComplex A ℤ) :
    E.map (K.homologyπ n) ≫ (exactHomologyIso E n).inv.app K =
      ((K.sc n).mapCyclesIso E).inv ≫
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ n := by
  refine (Iso.eq_inv_comp ((K.sc n).mapCyclesIso E)).2 ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ (exactHomologyIso E n).inv.app K)
    (exactHomologyIso_hom_app_homologyπ E n K).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg
    (fun z => ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ n ≫ z)
    ((exactHomologyIso E n).hom_inv_id_app K)).trans ?_
  exact Category.comp_id _

/-- **An exact functor commutes canonically with homology on the derived category.**  The
comparison is `exactHomologyIso` descended along the localization `DerivedCategory.Q`, which it
does descend because both sides of the statement are functors on the derived category and the
comparison on complexes is natural. -/
public def derivedHomologyIso [HasDerivedCategory A] [HasDerivedCategory B] :
    E.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B n ≅
      DerivedCategory.homologyFunctor A n ⋙ E :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (E.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B n))
    (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor A n ⋙ E)) _ _
    (Functor.isoWhiskerRight E.mapDerivedCategoryFactors
        (DerivedCategory.homologyFunctor B n) ≪≫
      Functor.isoWhiskerLeft (E.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors B n) ≪≫
      exactHomologyIso E n ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors A n).symm E)

end Abelian

section Abelian2

variable [Abelian A] [Abelian B] (E : A ⥤ B) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (n : ℤ)

/-- The comparison on homotopy categories, before descending along the quotient functor.
Only three factors appear because `HomotopyCategory.quotient A c ⋙ E.mapHomotopyCategory c`
and `E.mapHomologicalComplex c ⋙ HomotopyCategory.quotient B c` are the same functor. -/
public def quotHomologyIso :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E) ≅
      HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n) :=
  Functor.isoWhiskerRight
      (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) n) E ≪≫
    (exactHomologyIso E n).symm ≪≫
    Functor.isoWhiskerLeft (E.mapHomologicalComplex (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℤ) n).symm

/-- The homology comparison for an exact functor descends to homotopy categories. -/
public def homotopyHomologyIso :
    HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E ≅
      E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n :=
  Localization.liftNatIso (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)) _ _
    (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E)
    (E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n) (quotHomologyIso E n)

end Abelian2

section Source

variable {P : Type u₂} {G : Type u₃} [Category.{v₂} P] [Category.{v₃} G]
  [Abelian A] [Abelian P] [Abelian G] [HasDerivedCategory P] [HasDerivedCategory G]
  (F : A ⥤ P) [F.Additive] (E : P ⥤ G) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (q : ℤ)

/-- The comparison of the sources of the two right derived functors computing, respectively,
the `q`-th homology of the complex of `F`-images seen through `E`, and the `q`-th homology of
the complex of `F ⋙ E`-images.

No associator appears: `(F.mapHomotopyCategory c ⋙ DerivedCategory.Qh) ⋙ H` and
`F.mapHomotopyCategory c ⋙ (DerivedCategory.Qh ⋙ H)` are the same functor, and keeping the
chain to four factors is what makes `derivedSourceIso_hom_app` hold by `rfl`. -/
public def derivedSourceIso :
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙
        DerivedCategory.homologyFunctor P q) ⋙ E ≅
      (F ⋙ E).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor G q) :=
  Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ))
      (Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactorsh P q) E) ≪≫
    Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ))
      (homotopyHomologyIso E q) ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ E)) (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctor G (ComplexShape.up ℤ) q) ≪≫
    Functor.isoWhiskerLeft ((F ⋙ E).mapHomotopyCategory (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctorFactorsh G q).symm

end Source

section Identity

universe w₁

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]

/-- **The identity functor induces the identity functor on the unbounded derived category.**
`CategoryTheory.Functor.mapHomologicalComplexIdIso` lifted through the localization of the
category of cochain complexes at the quasi-isomorphisms. -/
public def mapDerivedCategoryIdIso : (𝟭 C₁).mapDerivedCategory ≅ 𝟭 (DerivedCategory C₁) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((𝟭 C₁).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q (𝟭 C₁).mapDerivedCategory (𝟭 _)
    (Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso C₁ (ComplexShape.up ℤ))
      DerivedCategory.Q ≪≫ Functor.leftUnitor _)

end Identity

end DCAG.Homology

end
