/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SchemeModule.QuasiCoherentEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Morphisms
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.FibreVanishing
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Product
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Composition
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.KernelTriangle
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Twist
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport

/-!
# The square of the transform of the Poincaré bundle

Let `A` be an abelian variety of dimension one over a field `k` and `𝒫` the Poincaré sheaf on
`A ×_k A`, on algebraic spaces over a base `S`. Mukai's proof that `Φ_𝒫` is an equivalence
[Muk81, Theorem 2.2]: the kernel of `Φ_𝒫 ∘ Φ_𝒫` is
`R p₁₃_*(p₁₂^*𝒫 ⊗ p₂₃^*𝒫)`. By `p₁₂^*𝒫 ⊗ p₂₃^*𝒫 ≅ n^*𝒫`, for `n (a, b, c) = (a + c, b)`, and flat
base change it is `m^* R p₁_*𝒫`, and by `R p₁_*𝒫 ≅ e_*𝒪[-1]` it is the structure sheaf of the graph
of `-1`, placed in degree one. So `Φ_𝒫 ∘ Φ_𝒫 ≅ (-1)^*[-1]`.

## Main results

* `DCAG.Examples.nonempty_convolution_iso_graph`: the kernel of `Φ_𝒫 ∘ Φ_𝒫`.
* `DCAG.Examples.isEquivalenceOn_transformOver_poincareKernel_of_isos`: `Φ_𝒫` is an equivalence,
  from the two isomorphisms.

## Tags

Poincaré bundle, Fourier–Mukai transform, convolution of kernels
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries DCAG.IntegralTransform
  DCAG.Examples.Elliptic DCAG.BaseChange DCAG.Equivalence DCAG.Openness
open scoped CategoryTheory.MonObj

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] BigFppfSite.hasPullbacks_schemes
  Space.preservesLimitsOfShape_walkingCospan_toScheme

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S) {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

section SiteHom

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]

/-- A morphism of schemes of finite type over `k`, as a morphism of the site. -/
abbrev siteHom (g : X ⟶ Y) : overObject hS hk σ X ⟶ overObject hS hk σ Y :=
  Over.homMk ⟨g.left⟩ (by
    ext1
    change g.left ≫ Y.hom ≫ σ = X.hom ≫ σ
    rw [← Category.assoc, Over.w g])

/-- A morphism of schemes of finite type over `k`, as a morphism of algebraic spaces. -/
abbrev spaceHom (g : X ⟶ Y) :
    schemeSpace (overObject hS hk σ X) ⟶ schemeSpace (overObject hS hk σ Y) :=
  schemeSpaceMap (siteHom hS hk σ g)

/-- The morphism of algebraic spaces of a composite is the composite of the morphisms. -/
theorem spaceHom_comp {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (g : X ⟶ Y) (h : Y ⟶ Z) :
    spaceHom hS hk σ (g ≫ h) = spaceHom hS hk σ g ≫ spaceHom hS hk σ h :=
  (schemeSpaceMap_comp (siteHom hS hk σ g) (siteHom hS hk σ h) :)

/-- The morphism of algebraic spaces of the identity is the identity. -/
theorem spaceHom_id : spaceHom hS hk σ (𝟙 X) = 𝟙 _ :=
  schemeSpaceMap_id _

/-- A cartesian square of schemes of finite type over `k` is cartesian on algebraic spaces. -/
theorem isPullback_spaceHom {P Z : Over (Spec (.of k))} [LocallyOfFiniteType P.hom]
    [QuasiCompact P.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback p q f g) :
    IsPullback (spaceHom hS hk σ p) (spaceHom hS hk σ q) (spaceHom hS hk σ f)
      (spaceHom hS hk σ g) := by
  refine isPullback_schemeSpaceMap_iff.2 (IsPullback.of_map (BigFppfOver.toScheme B S hS) ?_
    (h.map (Over.forget _)))
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg CommaMorphism.left h.w

end SiteHom

section General

variable {hS}

/-- Flat base change along a cartesian square of algebraic spaces, for `f` or `g` flat. -/
theorem _root_.DCAG.AlgebraicSpace.nonempty_pull_push_iso
    {X Y X' P : AlgebraicSpaces B S hS} {f : Y ⟶ X} {g : X' ⟶ X}
    {p : P ⟶ X'} {q : P ⟶ Y} (sq : IsPullback q p f g) (hf : IsProperHom f)
    (hfl : IsFlatHom f ∨ IsFlatHom g) {E : D B S hS Y} (hE : Dqc Y E) :
    Nonempty ((pull g).obj ((push f).obj E) ≅ (push p).obj ((pull q).obj E)) := by
  rcases hfl with h | h
  · have := isIso_smallEtaleDerivedBaseChangeMap_of_isFlat sq
      (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf) h E hE
    exact ⟨asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g p q sq.w E)⟩
  · have : IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g p q sq.w E) :=
      DCAG.BaseChange.flatBaseChangePulled B S hS sq
      (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf) h E hE
    exact ⟨asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g p q sq.w E)⟩

/-- A functor whose square is an equivalence is an equivalence. -/
theorem _root_.CategoryTheory.Functor.isEquivalence_of_comp_self
    {C : Type*} [Category* C] (F : C ⥤ C)
    [(F ⋙ F).IsEquivalence] : F.IsEquivalence := by
  have : F.Faithful := Functor.Faithful.of_comp F F
  have : F.Full := by
    refine ⟨fun {X Y} g ↦ ?_⟩
    obtain ⟨f, hf⟩ := (F ⋙ F).map_surjective (F.map g)
    exact ⟨f, F.map_injective hf⟩
  have : F.EssSurj :=
    ⟨fun Y ↦ ⟨F.obj ((F ⋙ F).objPreimage Y), ⟨(F ⋙ F).objObjPreimageIso Y⟩⟩⟩
  exact { }

section Represented

variable (T : BigFppfOver B S hS)
  (M : ((BigFppfOver.toScheme B S hS).obj T).Modules)

/-- The complex of `M` is `ε^*` of `M` placed in degree zero. -/
def _root_.DCAG.AlgebraicSpace.representedModuleSingleIsoAssociated : representedModuleSingle T M ≅
    (schemeAssociated T).obj ((DerivedCategory.singleFunctor _ 0).obj M) :=
  (((schemeAssociatedModule T).mapDerivedCategorySingleFunctor 0).app M).symm

/-- A quasi-coherent module placed in degree zero has quasi-coherent cohomology, on a scheme. -/
theorem _root_.DCAG.AlgebraicSpace.derivedQuasiCoherent_single [M.IsQuasicoherent] :
    DCAG.Duality.derivedQuasiCoherent ((BigFppfOver.toScheme B S hS).obj T)
      ((DerivedCategory.singleFunctor _ 0).obj M) := by
  intro n
  by_cases h : n = 0
  · subst h
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm
      (inferInstanceAs M.IsQuasicoherent)
  · exact (SheafOfModules.isQuasicoherent _).prop_of_isZero
      (DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ (Ne.symm h))

/-- A quasi-coherent module on a scheme, as a complex in degree zero on its algebraic space, lies in
`D_qc`. -/
theorem _root_.DCAG.AlgebraicSpace.dqc_representedModuleSingle [M.IsQuasicoherent] :
    Dqc (schemeSpace T) (representedModuleSingle T M) := by
  obtain ⟨h, _⟩ := isEquivalenceOn_dqc_schemeAssociated T
  have : (Dqc (schemeSpace T)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.instIsClosedUnderIsomorphismsDqc (schemeSpace T)
  exact (Dqc _).prop_of_iso (representedModuleSingleIsoAssociated T M).symm
    (h _ (derivedQuasiCoherent_single T M))

end Represented

/-- For `p` proper, the transform with kernel `RΔ_*𝒪` is an equivalence on `D^b_coh`. -/
theorem _root_.DCAG.IntegralTransform.isEquivalenceOn_diag
    {X Z : AlgebraicSpaces B S hS} {p : X ⟶ Z} (hp : IsProperHom p) :
    IsEquivalenceOn (DbCoh X) (DbCoh X) (transformOver p p (diagKernel p)) := by
  obtain ⟨i⟩ := IntegralTransform.nonempty_transformOver_diagKernel_iso p hp
  refine (isEquivalenceOn_iff_of_iso (F' := 𝟭 _) (Functor.leftUnitor _ ≪≫ i.symm)
    BaseChange.dbCoh_le_dqc BaseChange.dbCoh_le_dqc).2 (isEquivalenceOn_iff.2
    ⟨CategoricalPreliminaries.fullyFaithfulOn_iff_exists.2
      ⟨fun _ hE ↦ hE, inferInstance, inferInstance⟩,
      fun N hN ↦ ⟨N, hN, ⟨Iso.refl _⟩⟩⟩)

end General

/-- A product over `k` of proper schemes is proper. -/
instance instIsProperTensorObjHom (X Y : Over (Spec (.of k))) [IsProper X.hom]
    [IsProper Y.hom] : IsProper (X ⊗ Y).hom :=
  inferInstanceAs (IsProper (pullback.fst X.hom Y.hom ≫ X.hom))

section Squares

variable (A : Over (Spec (.of k))) [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A]

/-- `n (a, b, c) = (a + c, b)`. -/
abbrev kernelAdd : (A ⊗ A) ⊗ A ⟶ A ⊗ A :=
  lift ((fst (A ⊗ A) A ≫ fst A A) * snd (A ⊗ A) A) (fst (A ⊗ A) A ≫ snd A A)

/-- `p₂₃ (a, b, c) = (b, c)`. -/
abbrev kernelSnd : (A ⊗ A) ⊗ A ⟶ A ⊗ A :=
  lift (fst (A ⊗ A) A ≫ snd A A) (snd (A ⊗ A) A)

/-- `p₁₃ (a, b, c) = (a, c)`. -/
abbrev kernelOuter : (A ⊗ A) ⊗ A ⟶ A ⊗ A :=
  lift (fst (A ⊗ A) A ≫ fst A A) (snd (A ⊗ A) A)

omit [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A] in
/-- `(a, b, c)` is the fibre product of `(a, b)` and `(b, c)` over `b`. -/
theorem isPullback_triple :
    IsPullback (fst (A ⊗ A) A) (kernelSnd A) (snd A A) (fst A A) := by
  have hw : fst (A ⊗ A) A ≫ snd A A = kernelSnd A ≫ fst A A := (lift_fst _ _).symm
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift s.fst (s.snd ≫ snd A A)) (fun s ↦ lift_fst _ _) (fun s ↦ ?_)
    (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst_assoc, s.condition]
    · rw [Category.assoc, lift_snd, lift_snd]
  · refine hom_ext _ _ ?_ ?_
    · rw [h₁, lift_fst]
    · rw [lift_snd, ← h₂, Category.assoc, lift_snd]

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- The morphism `n (a, b, c) = (a + c, b)` is the base change of `m` along `p₁`. -/
theorem isPullback_kernelAdd :
    IsPullback (kernelAdd A) (kernelOuter A) (fst A A) μ[A] := by
  have hm (T : Over (Spec (.of k))) (f : T ⟶ A ⊗ A) :
      f ≫ μ[A] = (f ≫ fst A A) * (f ≫ snd A A) := by
    rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
  have hw : kernelAdd A ≫ fst A A = kernelOuter A ≫ μ[A] := by
    rw [hm, lift_fst, lift_fst, lift_snd]
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift (lift (s.snd ≫ fst A A) (s.fst ≫ snd A A)) (s.snd ≫ snd A A))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, MonObj.comp_mul, lift_fst_assoc, lift_snd]
      rw [← hm, s.condition]
    · simp only [Category.assoc, lift_snd, lift_fst_assoc]
  · refine hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, lift_fst_assoc]
    · simp only [Category.assoc, lift_snd]
  · refine hom_ext _ _ (hom_ext _ _ ?_ ?_) ?_
    · simp only [lift_fst, ← h₂, Category.assoc]
    · simp only [lift_fst, lift_snd, ← h₁, Category.assoc]
    · simp only [lift_snd, ← h₂, Category.assoc]

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- The graph `a ↦ (a, -a)` of `-1` is the fibre of `m` over the unit. -/
theorem isPullback_graph :
    IsPullback (lift (𝟙 A) ι[A]) (toUnit A) μ[A] η[A] := by
  have hw : lift (𝟙 A) ι[A] ≫ μ[A] = toUnit A ≫ η[A] := GrpObj.right_inv A
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst A A) (fun s ↦ ?_)
    (fun s ↦ toUnit_unique _ _) (fun s m hm _ ↦ ?_)⟩⟩
  · have h : (s.fst ≫ fst A A) * (s.fst ≫ snd A A) = 1 := by
      rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id, s.condition, Hom.one_def,
        toUnit_unique s.snd (toUnit _)]
    refine hom_ext _ _ (by simp) ?_
    rw [Category.assoc, lift_snd, eq_inv_of_mul_eq_one_right h, Hom.inv_def, Category.assoc]
  · rw [← hm, Category.assoc, lift_fst, Category.comp_id]

end Squares

section Kernel

variable (A : Over (Spec (.of k))) [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A]

local notation "πA" => schemeSpaceMap (overHom hS hk σ A)
local notation "sA" => spaceHom hS hk σ

/-- The structure morphism of `A` is proper, as a morphism of algebraic spaces. -/
theorem isProperHom_structure : IsProperHom πA :=
  (Examples.Elliptic.isProper_yoneda_map_iff (overHom hS hk σ A)).2
    (inferInstanceAs (IsProper A.hom))

/-- The structure morphism of `A` is flat, as a morphism of algebraic spaces. -/
theorem isFlatHom_structure : IsFlatHom πA :=
  isFlat_yoneda_map B S hS (overHom hS hk σ A) (inferInstanceAs (Flat A.hom))

/-- The square of the two projections of `A ×_k A` is cartesian in algebraic spaces. -/
theorem isPullback_square : IsPullback (sA (fst A A)) (sA (snd A A)) πA πA := by
  refine isPullback_schemeSpaceMap_iff.2 (IsPullback.of_map (BigFppfOver.toScheme B S hS) ?_
    (IsPullback.of_hasPullback A.hom A.hom))
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp]
  exact pullback.condition

/-- The algebraic space of the scheme `A ×_k A` is the fibre product of the spaces. -/
def squareIso : schemeSpace (overObject hS hk σ (A ⊗ A)) ≅ pullback πA πA :=
  (isPullback_square hS hk σ A).isoPullback

/-- The isomorphism `squareIso` is compatible with the first projections. -/
theorem squareIso_hom_fst : (squareIso hS hk σ A).hom ≫ pullback.fst πA πA = sA (fst A A) :=
  IsPullback.isoPullback_hom_fst _

/-- The isomorphism `squareIso` is compatible with the second projections. -/
theorem squareIso_hom_snd : (squareIso hS hk σ A).hom ≫ pullback.snd πA πA = sA (snd A A) :=
  IsPullback.isoPullback_hom_snd _

/-- `(a, b, c)` is the fibre product of `(a, b)` and `(b, c)` over `b`. -/
theorem isPullback_tripleSpace :
    IsPullback (sA (fst (A ⊗ A) A) ≫ (squareIso hS hk σ A).hom)
      (sA (kernelSnd A) ≫ (squareIso hS hk σ A).hom) (pullback.snd πA πA) (pullback.fst πA πA) := by
  refine (isPullback_spaceHom hS hk σ (isPullback_triple A)).of_iso (Iso.refl _)
    (squareIso hS hk σ A) (squareIso hS hk σ A) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
  · rw [Iso.refl_hom, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id, squareIso_hom_snd]
  · rw [Iso.refl_hom, Category.comp_id, squareIso_hom_fst]

/-- The algebraic space of `A ×_k A ×_k A` is the triple product of the spaces. -/
def tripleIso : schemeSpace (overObject hS hk σ ((A ⊗ A) ⊗ A)) ≅ triple πA πA πA :=
  (isPullback_tripleSpace hS hk σ A).isoPullback

/-- The isomorphism `tripleIso` is compatible with the projections `p₁₂`. -/
theorem tripleIso_hom_p₁₂ : (tripleIso hS hk σ A).hom ≫ p₁₂ πA πA πA =
    sA (fst (A ⊗ A) A) ≫ (squareIso hS hk σ A).hom :=
  IsPullback.isoPullback_hom_fst _

/-- The isomorphism `tripleIso` is compatible with the projections `p₂₃`. -/
theorem tripleIso_hom_p₂₃ : (tripleIso hS hk σ A).hom ≫ p₂₃ πA πA πA =
    sA (kernelSnd A) ≫ (squareIso hS hk σ A).hom :=
  IsPullback.isoPullback_hom_snd _

/-- The isomorphism `tripleIso` is compatible with the projections `p₁₃`. -/
theorem tripleIso_hom_p₁₃ : (tripleIso hS hk σ A).hom ≫ p₁₃ πA πA πA =
    sA (kernelOuter A) ≫ (squareIso hS hk σ A).hom := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, tripleIso_hom_p₁₂, Category.assoc, squareIso_hom_fst,
      ← spaceHom_comp, ← spaceHom_comp, lift_fst]
  · simp only [Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, tripleIso_hom_p₂₃, Category.assoc, squareIso_hom_snd,
      ← spaceHom_comp, ← spaceHom_comp, lift_snd, lift_snd]

variable (hA : topologicalKrullDim A.left = 1)

include hA in
/-- The Poincaré sheaf is quasi-coherent. -/
theorem isQuasicoherent_poincareSheaf :
    (DCAG.Groupoids.poincareSheaf A).IsQuasicoherent :=
  have := DCAG.Groupoids.isInvertible_poincareSheaf A hA
  DCAG.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible _ _

include hA in
/-- The Poincaré sheaf, as a complex in degree zero on the algebraic space of `A ×_k A`, lies in
`D_qc`. -/
theorem dqc_representedModuleSingle_poincareSheaf :
    Dqc _ (representedModuleSingle (overObject hS hk σ (A ⊗ A))
      (DCAG.Groupoids.poincareSheaf A)) :=
  have : SheafOfModules.IsQuasicoherent (R := ((BigFppfOver.toScheme B S hS).obj
      (overObject hS hk σ (A ⊗ A))).ringCatSheaf) (DCAG.Groupoids.poincareSheaf A) :=
    isQuasicoherent_poincareSheaf A hA
  dqc_representedModuleSingle _ _

include hA in
/-- The Poincaré kernel, read on the scheme `A ×_k A`. -/
theorem nonempty_pull_squareIso_poincareKernel :
    Nonempty ((pull (squareIso hS hk σ A).hom).obj (poincareKernel hS hk σ A) ≅
      representedModuleSingle (overObject hS hk σ (A ⊗ A)) (DCAG.Groupoids.poincareSheaf A)) := by
  have hw : siteHom hS hk σ (fst A A) ≫ overHom hS hk σ A =
      siteHom hS hk σ (snd A A) ≫ overHom hS hk σ A := by
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp]
    exact pullback.condition
  set g : overObject hS hk σ (A ⊗ A) ⟶ squareObject hS hk σ A :=
    pullback.lift (siteHom hS hk σ (fst A A)) (siteHom hS hk σ (snd A A)) hw with hg
  have h : (squareIso hS hk σ A).hom ≫ (squareSpaceIso hS hk σ A).hom = schemeSpaceMap g := by
    refine (isPullback_schemeSpaceMap_iff.2 (IsPullback.of_hasPullback (overHom hS hk σ A)
      (overHom hS hk σ A))).hom_ext ?_ ?_
    · rw [Category.assoc, squareSpaceIso_hom_fst, squareIso_hom_fst, ← schemeSpaceMap_comp, hg,
        pullback.lift_fst]
    · rw [Category.assoc, squareSpaceIso_hom_snd, squareIso_hom_snd, ← schemeSpaceMap_comp, hg,
        pullback.lift_snd]
  have ht : (BigFppfOver.toScheme B S hS).map g ≫ (squareSchemeIso hS hk σ A).hom =
      𝟙 (A ⊗ A).left := by
    refine pullback.hom_ext (f := A.hom) (g := A.hom) ?_ ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (squareSchemeIso_hom_fst hS hk σ A)).trans ?_
      rw [← Functor.map_comp, hg, pullback.lift_fst]
      exact (Category.id_comp _).symm
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (squareSchemeIso_hom_snd hS hk σ A)).trans ?_
      rw [← Functor.map_comp, hg, pullback.lift_snd]
      exact (Category.id_comp _).symm
  obtain ⟨e⟩ := nonempty_pull_schemeModule_iso _ _ (squareIso hS hk σ A).hom g h ht
    (DCAG.Groupoids.poincareSheaf A) (DCAG.Groupoids.isInvertible_poincareSheaf A hA)
  exact ⟨e ≪≫ representedModuleSingleMapIso _
    ((Scheme.Modules.pullbackId (A ⊗ A).left).app _)⟩

variable (eTensor : DCAG.SheafOfModules.schemeTensor ((A ⊗ A) ⊗ A).left
    ((Scheme.Modules.pullback (fst (A ⊗ A) A).left).obj (DCAG.Groupoids.poincareSheaf A))
    ((Scheme.Modules.pullback (kernelSnd A).left).obj (DCAG.Groupoids.poincareSheaf A)) ≅
  (Scheme.Modules.pullback (kernelAdd A).left).obj (DCAG.Groupoids.poincareSheaf A))

include hA eTensor in
/-- The isomorphism `p₁₂^*𝒫 ⊗^L p₂₃^*𝒫 ≅ n^*𝒫` on algebraic spaces. -/
theorem nonempty_pull_tripleIso_convMiddle :
    Nonempty ((pull (tripleIso hS hk σ A).hom).obj
        (convMiddle πA πA πA (poincareKernel hS hk σ A) (poincareKernel hS hk σ A)) ≅
      (pull (sA (kernelAdd A))).obj
        ((pull (squareIso hS hk σ A).hom).obj (poincareKernel hS hk σ A))) := by
  have hP := DCAG.Groupoids.isInvertible_poincareSheaf A hA
  obtain ⟨e⟩ := nonempty_pull_squareIso_poincareKernel hS hk σ A hA
  have key {T : Over (Spec (.of k))} [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
      (g : T ⟶ A ⊗ A) : Nonempty ((pull (sA g)).obj
        ((pull (squareIso hS hk σ A).hom).obj (poincareKernel hS hk σ A)) ≅
      representedModuleSingle (overObject hS hk σ T)
        ((Scheme.Modules.pullback g.left).obj (DCAG.Groupoids.poincareSheaf A))) :=
    ⟨(pull (sA g)).mapIso e ≪≫ representedModuleSinglePullbackIso (siteHom hS hk σ g) _ hP⟩
  have leg (q : triple πA πA πA ⟶ pullback πA πA) (g : (A ⊗ A) ⊗ A ⟶ A ⊗ A)
      (hq : (tripleIso hS hk σ A).hom ≫ q = sA g ≫ (squareIso hS hk σ A).hom) :
      Nonempty ((pull (tripleIso hS hk σ A).hom).obj ((pull q).obj (poincareKernel hS hk σ A)) ≅
        representedModuleSingle (overObject hS hk σ ((A ⊗ A) ⊗ A))
          ((Scheme.Modules.pullback g.left).obj (DCAG.Groupoids.poincareSheaf A))) := by
    obtain ⟨d⟩ := key g
    exact ⟨((BaseChange.pullComp B S hS (tripleIso hS hk σ A).hom q).app _).symm ≪≫
      (eqToIso (congrArg pull hq)).app _ ≪≫
      (BaseChange.pullComp B S hS (sA g) (squareIso hS hk σ A).hom).app _ ≪≫ d⟩
  obtain ⟨a⟩ := leg _ _ (tripleIso_hom_p₁₂ hS hk σ A)
  obtain ⟨b⟩ := leg _ _ (tripleIso_hom_p₂₃ hS hk σ A)
  obtain ⟨c⟩ := key (kernelAdd A)
  have hinv := DCAG.Groupoids.isInvertible_pullbackOver (kernelSnd A) _ hP
  exact ⟨AlgebraicSpace.pullTensorIso (tripleIso hS hk σ A).hom _ _ ≪≫
    ((tensor _).mapIso a).app _ ≪≫ ((tensor _).obj _).mapIso b ≪≫
    (representedModuleSingleTensorIso (overObject hS hk σ ((A ⊗ A) ⊗ A)) _ _ hinv).symm ≪≫
    representedModuleSingleMapIso _ eTensor ≪≫ c.symm⟩

include hA eTensor in
/-- The kernel `R p₁₃_*(p₁₂^*𝒫 ⊗^L p₂₃^*𝒫)` of `Φ_𝒫 ∘ Φ_𝒫` is `m^* R p₁_*𝒫`. -/
theorem nonempty_convolution_iso_pull_push :
    Nonempty (convolution πA πA πA (poincareKernel hS hk σ A) (poincareKernel hS hk σ A) ≅
      (push (squareIso hS hk σ A).hom).obj ((pull (sA μ[A])).obj
        ((push (sA (fst A A))).obj
          ((pull (squareIso hS hk σ A).hom).obj (poincareKernel hS hk σ A))))) := by
  obtain ⟨m⟩ := nonempty_pull_tripleIso_convMiddle hS hk σ A hA eTensor
  obtain ⟨e⟩ := nonempty_pull_squareIso_poincareKernel hS hk σ A hA
  have hsq : IsProperHom (sA (fst A A)) :=
    (Examples.Elliptic.isProper_yoneda_map_iff (siteHom hS hk σ (fst A A))).2
      (inferInstanceAs (IsProper (pullback.fst A.hom A.hom)))
  have hfl : IsFlatHom (sA (fst A A)) :=
    isFlat_yoneda_map B S hS (siteHom hS hk σ (fst A A))
      (inferInstanceAs (Flat (pullback.fst A.hom A.hom)))
  have hdqc : Dqc _ ((pull (squareIso hS hk σ A).hom).obj (poincareKernel hS hk σ A)) :=
    dqc_of_iso e.symm (dqc_representedModuleSingle_poincareSheaf hS hk σ A hA)
  obtain ⟨c⟩ := nonempty_pull_push_iso (isPullback_spaceHom hS hk σ (isPullback_kernelAdd A))
    hsq (.inl hfl) hdqc
  let M := convMiddle πA πA πA (poincareKernel hS hk σ A) (poincareKernel hS hk σ A)
  let ψ := tripleIso hS hk σ A
  exact ⟨(push (p₁₃ πA πA πA)).mapIso
      ((pullInvPullIso ψ M).symm ≪≫ ((pushIsoPull ψ).app _).symm) ≪≫
    ((canonicalPushComp ψ.hom (p₁₃ πA πA πA)).app _).symm ≪≫
    (eqToIso (congrArg push (tripleIso_hom_p₁₃ hS hk σ A))).app _ ≪≫
    (canonicalPushComp (sA (kernelOuter A)) (squareIso hS hk σ A).hom).app _ ≪≫
    (push (squareIso hS hk σ A).hom).mapIso ((push (sA (kernelOuter A))).mapIso m ≪≫ c.symm)⟩

variable (ePush : (Scheme.Modules.derivedPushforward (fst A A).left).obj
    ((DerivedCategory.singleFunctor (A ⊗ A).left.Modules 0).obj (DCAG.Groupoids.poincareSheaf A)) ≅
  (DerivedCategory.singleFunctor A.left.Modules 1).obj
    ((Scheme.Modules.pushforward (η[A]).left).obj (SheafOfModules.unit _)))

include hA in
/-- The Poincaré kernel lies in `D_qc`. -/
theorem dqc_poincareKernel : Dqc _ (poincareKernel hS hk σ A) := by
  obtain ⟨e⟩ := nonempty_pull_squareIso_poincareKernel hS hk σ A hA
  exact (dqc_pull_iso_iff (squareIso hS hk σ A) _).1
    (dqc_of_iso e.symm (dqc_representedModuleSingle_poincareSheaf hS hk σ A hA))

include hA in
/-- The Poincaré kernel is perfect. -/
theorem perf_poincareKernel : Perf _ (poincareKernel hS hk σ A) := by
  obtain ⟨e⟩ := nonempty_pull_squareIso_poincareKernel hS hk σ A hA
  have : DCAG.SheafOfModules.IsInvertible (A ⊗ A).left.sheaf.obj
      (A ⊗ A).left.ringCatSheaf.property (DCAG.Groupoids.poincareSheaf A) :=
    DCAG.Groupoids.isInvertible_poincareSheaf A hA
  have h : Perf (schemeSpace (overObject hS hk σ (A ⊗ A)))
      (representedModuleSingle _ (DCAG.Groupoids.poincareSheaf A)) :=
    RingedSite.IsPerfect.of_iso _
      (AlgebraicGeometry.Space.isPerfect_representedDerivedAssociatedModule B S hS _ _
        (AlgebraicGeometry.isPerfect_singleFunctor_of_isFiniteLocallyFree (A ⊗ A).left _
          (DCAG.Divisors.isFiniteLocallyFree_of_isInvertible _ _)))
      (representedModuleSingleIsoAssociated _ _).symm
  have h' : Perf _ ((pull (squareIso hS hk σ A).hom).obj (poincareKernel hS hk σ A)) :=
    RingedSite.IsPerfect.of_iso _ h e.symm
  exact RingedSite.IsPerfect.of_iso _
    (isPerfect_smallEtaleDerivedModulePullback (squareIso hS hk σ A).inv _ h')
    (pullInvPullIso (squareIso hS hk σ A) _)

include hA in
/-- `Φ_𝒫` maps `D^b_coh(A)` into itself. -/
theorem dbCoh_transformOver_poincareKernel :
    ∀ E, DbCoh _ E → DbCoh _ ((transformOver πA πA (poincareKernel hS hk σ A)).obj E) := by
  intro E hE
  have hX : IsNoetherianSpace (schemeSpace (overObject hS hk σ A)) :=
    DCAG.AlgebraicSpace.isNoetherianSpace_of_isProperHom_fieldSpace
      (isProperHom_structure hS hk σ A)
  have hp := isProperHom_structure hS hk σ A
  have hQ : IsNoetherianSpace (pullback πA πA) :=
    BaseChange.isNoetherianSpace_of_isProperHom _ hX (BaseChange.isProperHom_snd hp)
  have hfl : IsFlatHom (sA (fst A A)) :=
    isFlat_yoneda_map B S hS (siteHom hS hk σ (fst A A))
      (inferInstanceAs (Flat (pullback.fst A.hom A.hom)))
  have hE' : DbCoh _ ((pull (pullback.fst πA πA)).obj E) := by
    refine (DbCoh _).prop_of_iso (pullInvPullIso (squareIso hS hk σ A) _) ?_
    refine dbCoh_pull_iso (squareIso hS hk σ A).symm ?_
    exact (DbCoh _).prop_of_iso ((eqToIso (congrArg pull (squareIso_hom_fst hS hk σ A).symm)).app E
      ≪≫ (BaseChange.pullComp B S hS _ _).app E) (dbCoh_pull hfl hE)
  refine BaseChange.dbCoh_push_of_isProper _ hX (BaseChange.isProperHom_snd hp) ?_
  exact dbCoh_tensorObj_perf hQ.1 (perf_poincareKernel hS hk σ A hA) hE'

/-- `Γ (a) = (a, -a)`, the graph of the inversion. -/
abbrev graphHom : schemeSpace (overObject hS hk σ A) ⟶ pullback πA πA :=
  sA (lift (𝟙 A) ι[A]) ≫ (squareIso hS hk σ A).hom

/-- The first component of the graph of the inversion is the identity. -/
theorem graphHom_fst : graphHom hS hk σ A ≫ pullback.fst πA πA = 𝟙 _ := by
  rw [Category.assoc, squareIso_hom_fst, ← spaceHom_comp, lift_fst, spaceHom_id]

/-- The second component of the graph of the inversion is the inversion. -/
theorem graphHom_snd : graphHom hS hk σ A ≫ pullback.snd πA πA = sA (ι[A]) := by
  rw [Category.assoc, squareIso_hom_snd, ← spaceHom_comp, lift_snd]

/-- The transform with kernel `Γ_* 𝒪` is an equivalence on `D^b_coh`. -/
theorem isEquivalenceOn_transformOver_graph :
    IsEquivalenceOn (DbCoh (schemeSpace (overObject hS hk σ A)))
      (DbCoh (schemeSpace (overObject hS hk σ A)))
      (transformOver πA πA ((push (graphHom hS hk σ A)).obj (structureObj _))) := by
  have hι : sA (ι[A]) ≫ sA (ι[A]) = 𝟙 _ := by
    rw [← spaceHom_comp, show (ι[A] : A ⟶ A) ≫ ι[A] = 𝟙 A from GrpObj.inv_comp_inv A,
      spaceHom_id]
  have hιf : sA (ι[A]) ≫ πA = πA := by
    refine (schemeSpaceMap_comp _ _).symm.trans (congrArg schemeSpaceMap ?_)
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [Functor.map_comp]
    exact Over.w (ι[A] : A ⟶ A)
  let i : schemeSpace (overObject hS hk σ A) ≅ schemeSpace (overObject hS hk σ A) :=
    ⟨sA (ι[A]), sA (ι[A]), hι, hι⟩
  let t : pullback πA πA ≅ pullback πA πA :=
    ⟨pullback.map πA πA πA πA (𝟙 _) (sA (ι[A])) (𝟙 _) (by simp) (by simp [hιf]),
      pullback.map πA πA πA πA (𝟙 _) (sA (ι[A])) (𝟙 _) (by simp) (by simp [hιf]),
      pullback.hom_ext (by simp) (by simp [hι]), pullback.hom_ext (by simp) (by simp [hι])⟩
  have hΓ : graphHom hS hk σ A = pullback.diagonal πA ≫ t.inv := by
    refine pullback.hom_ext ?_ ?_
    · rw [graphHom_fst]; simp [t]
    · rw [graphHom_snd]; simp [t]
  have κ : (push (graphHom hS hk σ A)).obj (structureObj _) ≅ (pull t.hom).obj (diagKernel πA) :=
    (eqToIso (congrArg push hΓ)).app _ ≪≫ (canonicalPushComp _ t.inv).app _ ≪≫
      (pushIsoPull t.symm).app _
  exact DCAG.Openness.ffOrEquivOn_spanTransform_of_iso true (fun X ↦ DbCoh X)
    (fun _ ↦ inferInstance) (fun e _ hE ↦ dbCoh_pull_iso e hE) (pullback.fst πA πA)
    (pullback.snd πA πA) (diagKernel πA) _ _ _ (Iso.refl _) i t (by simp [t]) (by simp [t, i]) κ
    (isEquivalenceOn_diag (isProperHom_structure hS hk σ A))

include ePush hA in
/-- The isomorphism `R p₁_* 𝒫 ≅ (e_* 𝒪)[-1]` on algebraic spaces. -/
theorem nonempty_push_fst_iso :
    Nonempty ((push (sA (fst A A))).obj
        ((pull (squareIso hS hk σ A).hom).obj (poincareKernel hS hk σ A)) ≅
      ((push (pointSpaceHom hS hk σ η[A])).obj (structureObj _))⟦(-1 : ℤ)⟧) := by
  obtain ⟨e⟩ := nonempty_pull_squareIso_poincareKernel hS hk σ A hA
  have : SheafOfModules.IsQuasicoherent (R := ((BigFppfOver.toScheme B S hS).obj
      (overObject hS hk σ (A ⊗ A))).ringCatSheaf) (DCAG.Groupoids.poincareSheaf A) :=
    isQuasicoherent_poincareSheaf A hA
  have : QuasiCompact ((BigFppfOver.toScheme B S hS).map (siteHom hS hk σ (fst A A))) :=
    inferInstanceAs (QuasiCompact (pullback.fst A.hom A.hom))
  have : QuasiSeparated ((BigFppfOver.toScheme B S hS).map (siteHom hS hk σ (fst A A))) :=
    inferInstanceAs (QuasiSeparated (pullback.fst A.hom A.hom))
  have := isClosedImmersion_of_point A η[A]
  have : QuasiCompact ((BigFppfOver.toScheme B S hS).map (pointSiteHom hS hk σ η[A])) :=
    inferInstanceAs (QuasiCompact (η[A]).left)
  have : QuasiSeparated ((BigFppfOver.toScheme B S hS).map (pointSiteHom hS hk σ η[A])) :=
    inferInstanceAs (QuasiSeparated (η[A]).left)
  have h₁ := isIso_schemeAssociatedPushMap_app (siteHom hS hk σ (fst A A)) _
    (derivedQuasiCoherent_single (hS := hS) (overObject hS hk σ (A ⊗ A))
      (DCAG.Groupoids.poincareSheaf A))
  have h₂ := isIso_schemeAssociatedPushMap_app (pointSiteHom hS hk σ η[A]) _
    (derivedQuasiCoherent_single (hS := hS) (AlgebraicSpace.fieldObject hS hk σ)
      (SheafOfModules.unit _))
  let t := ((DerivedCategory.singleFunctors A.left.Modules).shiftIso 1 0 1 (by lia)).app
    ((Scheme.Modules.pushforward (η[A]).left).obj (SheafOfModules.unit _))
  exact ⟨(push (sA (fst A A))).mapIso (e ≪≫ representedModuleSingleIsoAssociated _ _) ≪≫
    (@asIso _ _ _ _ _ h₁).symm ≪≫
    (schemeAssociated (overObject hS hk σ A)).mapIso (ePush ≪≫
      (shiftShiftNeg _ (1 : ℤ)).symm ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso
        (t ≪≫ DCAG.AlgebraicGeometry.AffinePushforwardTExactness.derivedPushforwardSingleIso
          (η[A]).left 0 (SheafOfModules.unit _) inferInstance)) ≪≫
    ((schemeAssociated (overObject hS hk σ A)).commShiftIso (-1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso ((@asIso _ _ _ _ _ h₂) ≪≫
      (push (pointSpaceHom hS hk σ η[A])).mapIso (schemeAssociatedStructureIso _))⟩

include hA eTensor ePush in
/-- The kernel of `Φ_𝒫 ∘ Φ_𝒫` is `(Γ_* 𝒪)[-1]`, for the graph `Γ` of `-1`. -/
theorem nonempty_convolution_iso_graph :
    Nonempty (convolution πA πA πA (poincareKernel hS hk σ A) (poincareKernel hS hk σ A) ≅
      ((push (graphHom hS hk σ A)).obj (structureObj _))⟦(-1 : ℤ)⟧) := by
  obtain ⟨c⟩ := nonempty_convolution_iso_pull_push hS hk σ A hA eTensor
  obtain ⟨d⟩ := nonempty_push_fst_iso hS hk σ A hA ePush
  have hη : IsProperHom (pointSpaceHom hS hk σ η[A]) :=
    (Examples.Elliptic.isProper_yoneda_map_iff (pointSiteHom hS hk σ η[A])).2
      (have := isClosedImmersion_of_point A η[A]
       inferInstanceAs (IsProper (η[A]).left))
  have sq : IsPullback (sA (lift (𝟙 A) ι[A])) (schemeSpaceMap (overHom hS hk σ A))
      (sA μ[A]) (pointSpaceHom hS hk σ η[A]) := by
    refine isPullback_schemeSpaceMap_iff.2 (IsPullback.of_map (BigFppfOver.toScheme B S hS) ?_
      ((isPullback_graph A).map (Over.forget _)))
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp]
    exact congrArg CommaMorphism.left (isPullback_graph A).w
  have hμ : IsFlatHom (sA μ[A]) :=
    isFlat_yoneda_map B S hS (siteHom hS hk σ μ[A]) (flat_mul_left A)
  obtain ⟨b⟩ := nonempty_pull_push_iso sq.flip hη (.inr hμ) (dqc_structureObj _)
  let b' := b ≪≫ (push (sA (lift (𝟙 A) ι[A]))).mapIso
    (DCAG.IntegralTransform.Elliptic.pullStructureIso πA)
  exact ⟨c ≪≫ (push (squareIso hS hk σ A).hom).mapIso ((pull (sA μ[A])).mapIso d ≪≫
      ((pull (sA μ[A])).commShiftIso (-1 : ℤ)).app _ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso b') ≪≫
    ((push (squareIso hS hk σ A).hom).commShiftIso (-1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso ((canonicalPushComp _ _).app _).symm⟩

include hA eTensor ePush in
/-- `Φ_𝒫` is an equivalence of `D^b_coh(A)`, from the isomorphisms `p₁₂^*𝒫 ⊗ p₂₃^*𝒫 ≅ n^*𝒫` and
`R p₁_*𝒫 ≅ e_*𝒪[-1]`. -/
theorem isEquivalenceOn_transformOver_poincareKernel_of_isos :
    IsEquivalenceOn (DbCoh (schemeSpace (overObject hS hk σ A)))
      (DbCoh (schemeSpace (overObject hS hk σ A)))
      (transformOver πA πA (poincareKernel hS hk σ A)) := by
  set F := transformOver πA πA (poincareKernel hS hk σ A)
  have hFD := dbCoh_transformOver_poincareKernel hS hk σ A hA
  have hp := isProperHom_structure hS hk σ A
  have hK := dqc_poincareKernel hS hk σ A hA
  obtain ⟨c⟩ := nonempty_transformOver_comp_iso_convolution (f₁ := πA) (f₂ := πA) (f₃ := πA)
    hp (isFlatHom_structure hS hk σ A) hp hK hK
  obtain ⟨h⟩ := nonempty_convolution_iso_graph hS hk σ A hA eTensor ePush
  obtain ⟨hG, _⟩ := isEquivalenceOn_transformOver_graph hS hk σ A
  let P := DbCoh (schemeSpace (overObject hS hk σ A))
  let G := transformOver πA πA ((push (graphHom hS hk σ A)).obj (structureObj _))
  let κ : transformOver πA πA (convolution πA πA πA (poincareKernel hS hk σ A)
      (poincareKernel hS hk σ A)) ≅ G ⋙ shiftFunctor _ (-1 : ℤ) :=
    Functor.isoWhiskerLeft (pull (pullback.fst πA πA))
      (Functor.isoWhiskerRight ((tensor _).flip.mapIso h) (push (pullback.snd πA πA))) ≪≫
    spanTransformShiftIso _ _ _ (-1 : ℤ)
  let F' := P.lift (P.ι ⋙ F) fun X ↦ hFD X.obj X.property
  let G' := P.lift (P.ι ⋙ G) fun X ↦ hG X.obj X.property
  have : G'.IsEquivalence := by
    obtain ⟨_, h'⟩ := isEquivalenceOn_transformOver_graph hS hk σ A
    exact h'
  have i : F' ⋙ F' ≅ G' ⋙ shiftFunctor P.FullSubcategory (-1 : ℤ) :=
    ((P.fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE BaseChange.dbCoh_le_dqc) (c ≪≫
        Functor.isoWhiskerLeft _ κ) ≪≫
        Functor.isoWhiskerLeft G' (P.ι.commShiftIso (-1 : ℤ)).symm))
  have : (F' ⋙ F').IsEquivalence := Functor.isEquivalence_of_iso i.symm
  exact ⟨hFD, Functor.isEquivalence_of_comp_self F'⟩

end Kernel

end DCAG.Examples
