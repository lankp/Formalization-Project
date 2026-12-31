/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EssentiallySmallDerivedInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelianEssentiallySmall
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Localization.Opposite
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallHomComplex
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# The derived internal Hom on an essentially small ringed site

Let `X` be a ringed site whose morphisms, structure sheaf and modules lie in the universe `u` and
whose category is essentially `u`-small. This file constructs the derived internal Hom
`RSheafHom : D(O)ᵒᵖ ⥤ D(O) ⥤ D(O)` on the derived category of the `O`-modules with sections in `u`.

## Main definitions

* `AlgebraicGeometry.RingedSite.sheafHomComplexSmallBifunctor`: the internal Hom complex as a
  bifunctor.
* `AlgebraicGeometry.RingedSite.derivedSheafHomSmallBifunctor`: the bifunctor `RSheafHom`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomSmallComparison`: for a K-injective complex `M` the
  object `RSheafHom(K, M)` is the class of `SheafHom(K, M)`.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 0A95](https://stacks.math.columbia.edu/tag/0A95)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe c u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{c, u, u}) [EssentiallySmall.{u} X.C]

/-- The internal Hom complex as a bifunctor, contravariant in the first variable. -/
def sheafHomComplexSmallBifunctor :
    (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ ⥤
      CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ where
  obj K :=
    { obj := fun M ↦ sheafHomComplexSmall X K.unop M
      map := fun m ↦ homMapSmall X (𝟙 K.unop) m
      map_id := fun M ↦ homMapSmall_id X K.unop M
      map_comp := fun m m' ↦ by rw [← homMapSmall_comp, Category.comp_id] }
  map k :=
    { app := fun M ↦ homMapSmall X k.unop (𝟙 M)
      naturality := fun M M' m ↦ by
        change homMapSmall X (𝟙 _) m ≫ homMapSmall X k.unop (𝟙 M') =
          homMapSmall X k.unop (𝟙 M) ≫ homMapSmall X (𝟙 _) m
        rw [← homMapSmall_comp, ← homMapSmall_comp, Category.comp_id, Category.id_comp,
          Category.comp_id, Category.id_comp] }
  map_id K := NatTrans.ext (funext fun M ↦ homMapSmall_id X K.unop M)
  map_comp k k' := NatTrans.ext (funext fun M ↦ by
    change homMapSmall X (k'.unop ≫ k.unop) (𝟙 M) =
      homMapSmall X k.unop (𝟙 M) ≫ homMapSmall X k'.unop (𝟙 M)
    rw [← homMapSmall_comp, Category.comp_id])

variable [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The `O`-modules with sections in `u` on an essentially `u`-small ringed site form a Grothendieck
abelian category. -/
instance isGrothendieckAbelian_sheafOfModules_essentiallySmall :
    IsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (ringSheaf X.O)) :=
  SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _

/-- The functorial K-injective resolution of complexes of `O`-modules on an essentially small ringed
site. -/
abbrev kInjectiveResolutionSmall :
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ :=
  DCAG.Injectives.kInjectiveResolutionFunctor.{u}
    (SheafOfModules.{u} (ringSheaf X.O))

/-- The morphism from a complex of `O`-modules to its K-injective resolution. -/
abbrev kInjectiveAugmentationSmall :
    Functor.id (CochainComplex
        (SheafOfModules.{u} (ringSheaf X.O)) ℤ) ⟶
      kInjectiveResolutionSmall X :=
  DCAG.Injectives.kInjectiveResolutionInclusion.{u}
    (SheafOfModules.{u} (ringSheaf X.O))

/-- The morphism to the K-injective resolution is natural. -/
private theorem kInjectiveAugmentationSmall_comp_map
    {M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (m : M ⟶ M') :
    (kInjectiveAugmentationSmall X).app M ≫ (kInjectiveResolutionSmall X).map m =
      m ≫ (kInjectiveAugmentationSmall X).app M' :=
  ((kInjectiveAugmentationSmall X).naturality m).symm

/-- The K-injective resolution preserves quasi-isomorphisms. -/
theorem quasiIso_kInjectiveResolutionSmall_map
    {M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (m : M ⟶ M') [QuasiIso m] :
    QuasiIso ((kInjectiveResolutionSmall X).map m) := by
  have : QuasiIso ((kInjectiveAugmentationSmall X).app M ≫
      (kInjectiveResolutionSmall X).map m) := by
    rw [kInjectiveAugmentationSmall_comp_map]; infer_instance
  exact quasiIso_of_comp_left ((kInjectiveAugmentationSmall X).app M)
    ((kInjectiveResolutionSmall X).map m)

variable [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J AddCommGrpCat.{max c u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max c u}]
  [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]

/-- The bifunctor that sends `K` and `M` to the class of `SheafHom(K, I(M))`, where `I(M)` is the
K-injective resolution of `M`. -/
abbrev derivedSheafHomSmallModel :
    (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ ⥤
      CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ ⥤
        DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  sheafHomComplexSmallBifunctor X ⋙
    (Functor.whiskeringLeft _ _ _).obj (kInjectiveResolutionSmall X) ⋙
      (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q

/-- Quasi-isomorphisms of sources and of K-injective targets induce an isomorphism of the classes of
the internal Hom complexes. -/
private theorem isIso_Q_map_homMapSmall_of_quasiIso
    {K K' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    {I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (l : K' ⟶ K) [QuasiIso l] (i : I' ⟶ I) [QuasiIso i] [I'.IsKInjective] [I.IsKInjective] :
    IsIso (DerivedCategory.Q.map (homMapSmall X l i)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (homMapSmall_quasiIso X i l)

omit [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J AddCommGrpCat.{max c u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max c u}] in
/-- The value of `derivedSheafHomSmallModel` at a morphism of the first variable. -/
theorem derivedSheafHomSmallModel_map_app
    {K K' : (CochainComplex
      (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ} (k : K ⟶ K')
    (M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    ((derivedSheafHomSmallModel X).map k).app M =
      DerivedCategory.Q.map
        (homMapSmall X k.unop (𝟙 ((kInjectiveResolutionSmall X).obj M))) := rfl

omit [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J AddCommGrpCat.{max c u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max c u}] in
/-- The value of `derivedSheafHomSmallModel` at a morphism of the second variable. -/
theorem derivedSheafHomSmallModel_obj_map
    (K : (CochainComplex
      (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ)
    {M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (m : M ⟶ M') :
    ((derivedSheafHomSmallModel X).obj K).map m =
      DerivedCategory.Q.map
        (homMapSmall X (𝟙 K.unop) ((kInjectiveResolutionSmall X).map m)) := rfl

/-- The bifunctor `derivedSheafHomSmallModel` sends quasi-isomorphisms in both variables to
isomorphisms. -/
theorem derivedSheafHomSmallModel_inverts :
    MorphismProperty.IsInvertedBy₂
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (ringSheaf X.O))
          (ComplexShape.up ℤ)).op
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ))
      (derivedSheafHomSmallModel X) := by
  rintro ⟨K, M⟩ ⟨K', M'⟩ ⟨k, m⟩ ⟨hk, hm⟩
  have hk' : QuasiIso k.unop := (HomologicalComplex.mem_quasiIso_iff k.unop).1 hk
  have hm' : QuasiIso m := (HomologicalComplex.mem_quasiIso_iff m).1 hm
  have hRm : QuasiIso ((kInjectiveResolutionSmall X).map m) :=
    quasiIso_kInjectiveResolutionSmall_map X m
  have e1 : IsIso (((derivedSheafHomSmallModel X).map k).app M) := by
    rw [derivedSheafHomSmallModel_map_app]
    exact isIso_Q_map_homMapSmall_of_quasiIso X k.unop _
  have e2 : IsIso (((derivedSheafHomSmallModel X).obj K').map m) := by
    rw [derivedSheafHomSmallModel_obj_map]
    exact isIso_Q_map_homMapSmall_of_quasiIso X _ _
  rw [Functor.uncurry_obj_map]
  infer_instance

/-- The derived internal Hom `RSheafHom` on an essentially small ringed site, as a bifunctor on the
derived category of `O`-modules, contravariant in the first variable. -/
def derivedSheafHomSmallBifunctor :
    (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
        DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  Localization.lift₂ (derivedSheafHomSmallModel X) (derivedSheafHomSmallModel_inverts X)
    DerivedCategory.Q.op DerivedCategory.Q

/-- On complexes `RSheafHom` is `derivedSheafHomSmallModel`. -/
@[instance_reducible]
def derivedSheafHomSmallBifunctorLifting :
    Localization.Lifting₂ DerivedCategory.Q.op DerivedCategory.Q
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (ringSheaf X.O))
          (ComplexShape.up ℤ)).op
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ))
      (derivedSheafHomSmallModel X) (derivedSheafHomSmallBifunctor X) := by
  unfold derivedSheafHomSmallBifunctor
  infer_instance

attribute [local instance] derivedSheafHomSmallBifunctorLifting

/-- The isomorphism of bifunctors of complexes `RSheafHom(K, M) ≅ SheafHom(K, I(M))`. -/
abbrev derivedSheafHomSmallNatIso :
    (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q.op).obj
        DerivedCategory.Q).obj (derivedSheafHomSmallBifunctor X) ≅
      derivedSheafHomSmallModel X :=
  Localization.Lifting₂.iso DerivedCategory.Q.op DerivedCategory.Q
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)).op
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ))
    (derivedSheafHomSmallModel X) (derivedSheafHomSmallBifunctor X)

/-- The object `RSheafHom(K, M)` is the class of `SheafHom(K, I(M))`, where `I(M)` is the
K-injective resolution of `M`. -/
def derivedSheafHomSmallResolutionComparison
    (K M : CochainComplex
      (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    ((derivedSheafHomSmallBifunctor X).obj (op (DerivedCategory.Q.obj K))).obj
        (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj (sheafHomComplexSmall X K ((kInjectiveResolutionSmall X).obj M)) :=
  ((derivedSheafHomSmallNatIso X).app (op K)).app M

/-- For a K-injective complex `M` the morphism `SheafHom(K, M) ⟶ SheafHom(K, I(M))` is an
isomorphism in the derived category. -/
instance isIso_Q_map_homMapSmall_kInjectiveAugmentation
    (K M : CochainComplex
      (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [M.IsKInjective] :
    IsIso (DerivedCategory.Q.map
      (homMapSmall X (𝟙 K) ((kInjectiveAugmentationSmall X).app M))) := by
  have : ((Functor.id (CochainComplex
      (SheafOfModules.{u} (ringSheaf X.O)) ℤ)).obj M).IsKInjective :=
    inferInstanceAs M.IsKInjective
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (homMapSmall_quasiIso X ((kInjectiveAugmentationSmall X).app M) (𝟙 K))

/-- For a K-injective complex `M` the object `RSheafHom(K, M)` is the class of `SheafHom(K, M)`. -/
def derivedSheafHomSmallComparison
    (K M : CochainComplex
      (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [M.IsKInjective] :
    ((derivedSheafHomSmallBifunctor X).obj (op (DerivedCategory.Q.obj K))).obj
        (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj (sheafHomComplexSmall X K M) :=
  derivedSheafHomSmallResolutionComparison X K M ≪≫
    (asIso (DerivedCategory.Q.map
      (homMapSmall X (𝟙 K) ((kInjectiveAugmentationSmall X).app M)))).symm

end AlgebraicGeometry.RingedSite

end
