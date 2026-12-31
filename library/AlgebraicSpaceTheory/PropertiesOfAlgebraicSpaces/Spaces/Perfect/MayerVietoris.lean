/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietoris.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.Categories.Localization.NatTransMapDerivedCategory
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# Mayer–Vietoris for extensions by zero

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces and `P = U ×_X V`.
Restriction followed by extension by zero gives for every `𝒪_X`-module `F` a sequence
`0 ⟶ j_{P!}F|_P ⟶ j_{U!}F|_U ⊕ j_{V!}F|_V ⟶ F ⟶ 0`. If it is exact for all `F`, then every object
`E` of `D(𝒪_X)` has a distinguished triangle
`j_{P!}E|_P ⟶ j_{U!}E|_U ⊕ j_{V!}E|_V ⟶ E ⟶ (j_{P!}E|_P)[1]`.

## Main definitions

* `AlgebraicGeometry.Space.edsOpen`, `AlgebraicGeometry.Space.edsEtale`,
  `AlgebraicGeometry.Space.edsInter`: the spaces `U`, `V` and `U ×_X V` of an elementary
  distinguished square.
* `AlgebraicGeometry.Space.edsOpenHom`, `AlgebraicGeometry.Space.edsEtaleHom`,
  `AlgebraicGeometry.Space.edsInterHom`, `AlgebraicGeometry.Space.edsFst`,
  `AlgebraicGeometry.Space.edsSnd`: the morphisms between them and to `X`.

## Main results

* `CategoryTheory.exists_mem_distTriang_biprod_of_shortExact`: the triangle of a sequence of
  complexes `K ⟶ A ⊕ B ⟶ L` that is short exact in each degree.
* `CategoryTheory.mem_distTriang_biprod_of_natural_shortExact`: the triangle of the derived functors
  of four exact functors with a natural short exact sequence of this shape.
* `AlgebraicGeometry.Space.mem_distTriang_mayerVietoris`: the triangle for an elementary
  distinguished square.

## Implementation notes

The extensions by zero are arbitrary exact left adjoints of the restrictions.

## References

* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe w₁ w₂ v₁ v₂ u₁ u₂ u

namespace CategoryTheory

section Derived

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

/-- The identity of the derived category lifts the functor on complexes that the identity
induces. -/
instance Localization.liftingMapDerivedCategoryId :
    Localization.Lifting (DerivedCategory.Q (C := C₁))
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      ((𝟭 C₁).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (𝟭 (DerivedCategory C₁)) :=
  ⟨Iso.refl _⟩

/-- Let `f : K ⟶ A`, `g : K ⟶ B`, `h : A ⟶ L` and `k : B ⟶ L` be morphisms of complexes such that
`0 ⟶ K ⟶ A ⊕ B ⟶ L ⟶ 0` is short exact in each degree. Then `K ⟶ A ⊕ B ⟶ L` is part of a
distinguished triangle in the derived category. -/
theorem exists_mem_distTriang_biprod_of_shortExact {K A B L : CochainComplex C₂ ℤ} (f : K ⟶ A)
    (g : K ⟶ B) (h : A ⟶ L) (k : B ⟶ L)
    (hzero : ∀ n, biprod.lift (f.f n) (g.f n) ≫ biprod.desc (h.f n) (k.f n) = 0)
    (hex : ∀ n, (ShortComplex.mk _ _ (hzero n)).ShortExact) :
    ∃ δ, Triangle.mk (biprod.lift (DerivedCategory.Q.map f) (DerivedCategory.Q.map g))
      (biprod.desc (DerivedCategory.Q.map h) (DerivedCategory.Q.map k)) δ ∈
        distTriang (DerivedCategory C₂) := by
  let ev : ℤ → (CochainComplex C₂ ℤ ⥤ C₂) := HomologicalComplex.eval C₂ (ComplexShape.up ℤ)
  have h₁ (n : ℤ) : biprod.lift (f.f n) (g.f n) ≫ ((ev n).mapBiprod A B).inv =
      (biprod.lift f g).f n := biprod.lift_mapBiprod (ev n) A B f g
  have h₂ (n : ℤ) : ((ev n).mapBiprod A B).inv ≫ (biprod.desc h k).f n =
      biprod.desc (h.f n) (k.f n) := biprod.mapBiprod_inv_map_desc (ev n) A B h k
  have hz : biprod.lift f g ≫ biprod.desc h k = 0 := by
    ext n
    rw [HomologicalComplex.comp_f, ← h₁, assoc, h₂, hzero, HomologicalComplex.zero_f]
  have hS : (ShortComplex.mk _ _ hz).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
      ShortComplex.shortExact_of_iso (ShortComplex.isoMk
        (S₁ := ShortComplex.mk _ _ (hzero n)) (Iso.refl _) ((ev n).mapBiprod A B).symm (Iso.refl _)
        ((id_comp _).trans (h₁ n).symm) ((h₂ n).trans (comp_id _).symm)) (hex n)
  have : PreservesBinaryBiproducts (DerivedCategory.Q (C := C₂)) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  exact ⟨DerivedCategory.triangleOfSESδ hS,
    isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) _
      (Triangle.isoMk _ _ (Iso.refl _) (DerivedCategory.Q.mapBiprod A B).symm (Iso.refl _)
        ((biprod.lift_mapBiprod DerivedCategory.Q A B f g).trans (id_comp _).symm)
        ((comp_id _).trans (biprod.mapBiprod_inv_map_desc DerivedCategory.Q A B h k).symm)
        ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
          ((comp_id _).trans (id_comp _).symm)))⟩

/-- The value at `E` of the derived functor of an exact functor `F` is `F` applied to a complex that
represents `E`. -/
private def mapDerivedCategoryObjIso (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (E : DerivedCategory C₁) :
    F.mapDerivedCategory.obj E ≅ DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (DerivedCategory.Q.objPreimage E)) :=
  F.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫
    F.mapDerivedCategoryFactors.app _

/-- The isomorphism `mapDerivedCategoryObjIso` is natural in the functor. -/
private theorem mapDerivedCategory_app_comp_mapDerivedCategoryObjIso_hom {F G : C₁ ⥤ C₂}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G) (E : DerivedCategory C₁) :
    (NatTrans.mapDerivedCategory τ).app E ≫ (mapDerivedCategoryObjIso G E).hom =
      (mapDerivedCategoryObjIso F E).hom ≫ DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
          (DerivedCategory.Q.objPreimage E)) := by
  let K := DerivedCategory.Q.objPreimage E
  have hn := (NatTrans.mapDerivedCategory τ).naturality (DerivedCategory.Q.objObjPreimageIso E).inv
  have hq : (NatTrans.mapDerivedCategory τ).app (DerivedCategory.Q.obj K) ≫
      G.mapDerivedCategoryFactors.hom.app K = F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K) := by
    rw [NatTrans.mapDerivedCategory_app_Q_obj]
    simp
  simp only [mapDerivedCategoryObjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom, assoc]
  rw [← hq, ← assoc, ← assoc, hn]

variable {ΦP ΦU ΦV Ψ : C₁ ⥤ C₂}
  [ΦP.Additive] [PreservesFiniteLimits ΦP] [PreservesFiniteColimits ΦP]
  [ΦU.Additive] [PreservesFiniteLimits ΦU] [PreservesFiniteColimits ΦU]
  [ΦV.Additive] [PreservesFiniteLimits ΦV] [PreservesFiniteColimits ΦV]

/-- Let `Φ_P, Φ_U, Φ_V, Ψ : C₁ ⥤ C₂` be exact functors of abelian categories, and `a : Φ_P ⟶ Φ_U`,
`b : Φ_P ⟶ Φ_V`, `c_U : Φ_U ⟶ Ψ`, `c_V : Φ_V ⟶ Ψ` natural transformations such that
`0 ⟶ Φ_P M ⟶ Φ_U M ⊕ Φ_V M ⟶ Ψ M ⟶ 0` with the maps `(a, -b)` and `c_U + c_V` is short exact for
every `M`. Then every object `E` of the derived category has a distinguished triangle
`Φ_P E ⟶ Φ_U E ⊕ Φ_V E ⟶ Ψ E ⟶ (Φ_P E)[1]` with the derived transformations. -/
theorem mem_distTriang_biprod_of_natural_shortExact [Ψ.Additive] [PreservesFiniteLimits Ψ]
    [PreservesFiniteColimits Ψ] (a : ΦP ⟶ ΦU) (b : ΦP ⟶ ΦV) (cU : ΦU ⟶ Ψ) (cV : ΦV ⟶ Ψ)
    (hzero : ∀ M, biprod.lift (a.app M) (-(b.app M)) ≫
      biprod.desc (cU.app M) (cV.app M) = 0)
    (hex : ∀ M, (ShortComplex.mk (biprod.lift (a.app M) (-(b.app M)))
      (biprod.desc (cU.app M) (cV.app M)) (hzero M)).ShortExact)
    (E : DerivedCategory C₁) :
    ∃ δ, Triangle.mk
        (biprod.lift ((NatTrans.mapDerivedCategory a).app E)
          (-((NatTrans.mapDerivedCategory b).app E)))
        (biprod.desc ((NatTrans.mapDerivedCategory cU).app E)
          ((NatTrans.mapDerivedCategory cV).app E)) δ ∈
      distTriang (DerivedCategory C₂) := by
  let K := DerivedCategory.Q.objPreimage E
  let N {F G : C₁ ⥤ C₂} [F.Additive] [G.Additive] (τ : F ⟶ G) :=
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K
  obtain ⟨δ, hδ⟩ := exists_mem_distTriang_biprod_of_shortExact (N a) (-(N b)) (N cU) (N cV)
    (fun n ↦ hzero (K.X n)) (fun n ↦ hex (K.X n))
  let e (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :=
    mapDerivedCategoryObjIso F E
  refine ⟨(e Ψ).hom ≫ δ ≫ (e ΦP).inv⟦1⟧', isomorphic_distinguished _ hδ _ (Triangle.isoMk _ _
    (e ΦP) (biprod.mapIso (e ΦU) (e ΦV)) (e Ψ) ?_ ?_ ?_)⟩
  · refine biprod.hom_ext _ _ ?_ ?_
    · simpa using mapDerivedCategory_app_comp_mapDerivedCategoryObjIso_hom a E
    · simpa using mapDerivedCategory_app_comp_mapDerivedCategoryObjIso_hom b E
  · refine biprod.hom_ext' _ _ ?_ ?_
    · simpa using mapDerivedCategory_app_comp_mapDerivedCategoryObjIso_hom cU E
    · simpa using mapDerivedCategory_app_comp_mapDerivedCategoryObjIso_hom cV E
  · simp [← Functor.map_comp]

/-- The triangle of `mem_distTriang_biprod_of_natural_shortExact` for `Ψ` the identity, with third
term `E`. -/
theorem mem_distTriang_biprod_of_natural_shortExact_id {ΨP ΨU ΨV : C₁ ⥤ C₁}
    [ΨP.Additive] [PreservesFiniteLimits ΨP] [PreservesFiniteColimits ΨP]
    [ΨU.Additive] [PreservesFiniteLimits ΨU] [PreservesFiniteColimits ΨU]
    [ΨV.Additive] [PreservesFiniteLimits ΨV] [PreservesFiniteColimits ΨV]
    (a : ΨP ⟶ ΨU) (b : ΨP ⟶ ΨV) (cU : ΨU ⟶ 𝟭 C₁) (cV : ΨV ⟶ 𝟭 C₁)
    (hzero : ∀ M, biprod.lift (a.app M) (-(b.app M)) ≫
      biprod.desc (cU.app M) (cV.app M) = 0)
    (hex : ∀ M, (ShortComplex.mk (biprod.lift (a.app M) (-(b.app M)))
      (biprod.desc (cU.app M) (cV.app M)) (hzero M)).ShortExact)
    (E : DerivedCategory C₁) :
    ∃ δ, Triangle.mk
        (biprod.lift ((NatTrans.mapDerivedCategory a).app E)
          (-((NatTrans.mapDerivedCategory b).app E)))
        (biprod.desc ((NatTrans.mapDerivedCategory cU).app E)
            ((NatTrans.mapDerivedCategory cV).app E) ≫
          (Functor.mapDerivedCategoryIdIso C₁).hom.app E) δ ∈
      distTriang (DerivedCategory C₁) := by
  obtain ⟨δ, hδ⟩ := mem_distTriang_biprod_of_natural_shortExact a b cU cV hzero hex E
  refine ⟨(Functor.mapDerivedCategoryIdIso C₁).inv.app E ≫ δ, ?_⟩
  refine isomorphic_distinguished _ hδ _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    ((Functor.mapDerivedCategoryIdIso C₁).app E).symm ?_ ?_ ?_)
  · simp
  · simp
  · simp

end Derived

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The open subspace `U` of an elementary distinguished square. -/
def edsOpen : AlgebraicSpaces B S hS := ⟨Uo.toFunctor, hsq.isOpenSubspace.1⟩

/-- The algebraic space `V` of an elementary distinguished square. -/
def edsEtale : AlgebraicSpaces B S hS := ⟨V, hsq.isAlgebraicSpace⟩

/-- The open immersion `U ⟶ X` of an elementary distinguished square. -/
def edsOpenHom : edsOpen B S hS hsq ⟶ W := ObjectProperty.homMk Uo.ι

/-- The étale morphism `V ⟶ X` of an elementary distinguished square. -/
def edsEtaleHom : edsEtale B S hS hsq ⟶ W := ObjectProperty.homMk fV

/-- The fibre product `U ×_X V` of an elementary distinguished square. -/
def edsInter : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS (edsOpenHom B S hS hsq) (edsEtaleHom B S hS hsq)

/-- The projection `U ×_X V ⟶ U`. -/
def edsFst : edsInter B S hS hsq ⟶ edsOpen B S hS hsq :=
  ObjectProperty.homMk (pullback.fst (edsOpenHom B S hS hsq).hom (edsEtaleHom B S hS hsq).hom)

/-- The projection `U ×_X V ⟶ V`. -/
def edsSnd : edsInter B S hS hsq ⟶ edsEtale B S hS hsq :=
  ObjectProperty.homMk (pullback.snd (edsOpenHom B S hS hsq).hom (edsEtaleHom B S hS hsq).hom)

/-- The morphism `U ×_X V ⟶ X`, the composite through `U`. -/
def edsInterHom : edsInter B S hS hsq ⟶ W := edsFst B S hS hsq ≫ edsOpenHom B S hS hsq

/-- The space `U ×_X V` is the fibre product of `U` and `V` over `X`. -/
theorem isPullback_edsInter :
    IsPullback (edsFst B S hS hsq) (edsSnd B S hS hsq) (edsOpenHom B S hS hsq)
      (edsEtaleHom B S hS hsq) :=
  AlgebraicSpaces.isPullback_fiberProduct B S hS _ _

/-- The open immersion `U ⟶ X` is étale. -/
theorem isEtale_edsOpenHom : IsEtale B S hS (edsOpenHom B S hS hsq).hom :=
  isEtale_of_isOpenImmersion B S hS hsq.isOpenSubspace.2

/-- The morphism `V ⟶ X` is étale. -/
theorem isEtale_edsEtaleHom : IsEtale B S hS (edsEtaleHom B S hS hsq).hom :=
  hsq.isEtale

/-- The projection `U ×_X V ⟶ U` is étale. -/
theorem isEtale_edsFst : IsEtale B S hS (edsFst B S hS hsq).hom :=
  isEtale_of_isPullback B S hS (edsSnd B S hS hsq) (edsFst B S hS hsq)
    (edsEtaleHom B S hS hsq) (edsOpenHom B S hS hsq) (isPullback_edsInter B S hS hsq).flip
    (isEtale_edsEtaleHom B S hS hsq)

/-- The projection `U ×_X V ⟶ V` is étale. -/
theorem isEtale_edsSnd : IsEtale B S hS (edsSnd B S hS hsq).hom :=
  isEtale_of_isPullback B S hS (edsFst B S hS hsq) (edsSnd B S hS hsq)
    (edsOpenHom B S hS hsq) (edsEtaleHom B S hS hsq) (isPullback_edsInter B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)

/-- The morphism `U ×_X V ⟶ X` is étale. -/
theorem isEtale_edsInterHom : IsEtale B S hS (edsInterHom B S hS hsq).hom :=
  isEtale_comp B S hS (isEtale_edsFst B S hS hsq) (isEtale_edsOpenHom B S hS hsq)

end Square

section Triangle

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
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
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square, `P = U ×_X V`, and
`a : j_{P!}(-|_P) ⟶ j_{U!}(-|_U)` and `b : j_{P!}(-|_P) ⟶ j_{V!}(-|_V)` natural transformations such
that `0 ⟶ j_{P!}F|_P ⟶ j_{U!}F|_U ⊕ j_{V!}F|_V ⟶ F ⟶ 0`, with the maps `(a, -b)` and the sum of the
counits, is short exact for every `𝒪_X`-module `F`. Then every object `E` of `D(𝒪_X)` has a
distinguished triangle `j_{P!}E|_P ⟶ j_{U!}E|_U ⊕ j_{V!}E|_V ⟶ E ⟶ (j_{P!}E|_P)[1]` with the derived
transformations. -/
theorem mem_distTriang_mayerVietoris
    (a : etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙ shriekP ⟶
        etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq) ⋙ shriekU)
    (b : etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙ shriekP ⟶
        etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq) ⋙ shriekV)
    (hzero : ∀ F, biprod.lift (a.app F) (-(b.app F)) ≫
      biprod.desc (adjU.counit.app F) (adjV.counit.app F) = 0)
    (hMV : ∀ F, (ShortComplex.mk (biprod.lift (a.app F) (-(b.app F)))
      (biprod.desc (adjU.counit.app F) (adjV.counit.app F)) (hzero F)).ShortExact)
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ∃ δ, Triangle.mk
        (biprod.lift ((NatTrans.mapDerivedCategory a).app E)
          (-((NatTrans.mapDerivedCategory b).app E)))
        (biprod.desc ((NatTrans.mapDerivedCategory adjU.counit).app E)
            ((NatTrans.mapDerivedCategory adjV.counit).app E) ≫
          (Functor.mapDerivedCategoryIdIso
            (Modules.{u, u} B S hS W.1 W.2)).hom.app E) δ ∈
      distTriang (DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :=
  mem_distTriang_biprod_of_natural_shortExact_id a b adjU.counit adjV.counit hzero hMV E

end Triangle

end AlgebraicGeometry.Space
