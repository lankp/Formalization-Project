/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FittingIdealEtaleClopenSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePushforwardQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspacePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleIdealPullbackSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealAffineChartFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FlatCover
public import SchemeTheory.Schemes.DisjointUnion

/-!
# Fitting ideals of finite direct images along a clopen splitting

Let `φ : W ⟶ X` be étale and `τ : Z ⟶ X` finite. Let the fibre product `W ×_X Z` be the disjoint
union of `P₁` and `P₂`, with `P₁ ⟶ W` a closed immersion with ideal `I`.

## Main definitions

* `fibrePiece`: the open subspace of `W ×_X Z` on an open set of points.
* `finiteDirectImageUnit`: the direct image `f_* 𝒪_Z` along a finite morphism `f : Z ⟶ X`.

## Main results

* `chartSectionsIdeal_etaleIdealRestrict_fittingIdeal_eq_mul`: on affine étale charts of `W`, the
  inverse image of `Fit₀(τ_* 𝒪_Z)` is the product of `I` and `Fit₀` of the direct image of `𝒪` along
  `P₂ ⟶ W`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

/-- For finite modules `M ≅ (C / I) × N`, the ideal `Fit₀ M` is `I · Fit₀ N`. -/
private theorem fittingIdeal_zero_eq_mul_of_linearEquiv {C : Type u} [CommRing C]
    {M N : Type u} [AddCommGroup M] [Module C M] [Module.Finite C M]
    [AddCommGroup N] [Module C N] [Module.Finite C N] (I : Ideal C)
    (e : M ≃ₗ[C] (C ⧸ I) × N) :
    Module.fittingIdeal (R := C) (M := M) 0 = I * Module.fittingIdeal (R := C) (M := N) 0 := by
  have h := Module.fittingIdeal_eq_of_linearEquiv e 0
  simp only [Nat.cast_zero] at h
  rw [h, ((Module.fittingIdeal_basic_properties.{u, u, u, u} (R := C) (M := C ⧸ I)).2.1 N).1,
    (Module.fittingIdeal_basic_properties.{u, u, u, u} (R := C) (M := C ⧸ I)).2.2.2.2.2.2.2 I]

/-- Let the scheme `A` over the affine scheme `V` be the disjoint union of the open subschemes `A₁`
and `A₂`, with `A₁ ⟶ V` a closed immersion.  Then `Γ(A) ≅ Γ(V) / Ker(Γ(V) ⟶ Γ(A₁)) × Γ(A₂)` as
modules over `Γ(V)`. -/
private theorem AlgebraicGeometry.nonempty_linearEquiv_appTop_of_isCompl {V A A₁ A₂ : Scheme.{u}}
    [IsAffine V] (s : A ⟶ V) (i₁ : A₁ ⟶ A) (i₂ : A₂ ⟶ A) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (h : IsCompl i₁.opensRange i₂.opensRange) [IsClosedImmersion (i₁ ≫ s)] :
    letI := s.appTop.hom.toModule
    letI := (i₂ ≫ s).appTop.hom.toModule
    Nonempty (Γ(A, ⊤) ≃ₗ[Γ(V, ⊤)]
      (Γ(V, ⊤) ⧸ RingHom.ker (i₁ ≫ s).appTop.hom) × Γ(A₂, ⊤)) := by
  let := s.appTop.hom.toModule
  let := (i₂ ≫ s).appTop.hom.toModule
  let q := RingHom.quotientKerEquivOfSurjective
    (IsClosedImmersion.isAffine_surjective_of_isAffine (i₁ ≫ s)).2
  have he {A' : Scheme.{u}} (i : A' ⟶ A) (c : Γ(V, ⊤)) :
      i.appTop (s.appTop c) = (i ≫ s).appTop c :=
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop i s) c).symm
  let ψ : Γ(A, ⊤) →ₗ[Γ(V, ⊤)] (Γ(V, ⊤) ⧸ RingHom.ker (i₁ ≫ s).appTop.hom) × Γ(A₂, ⊤) :=
    { toFun x := (q.symm (i₁.appTop x), i₂.appTop x)
      map_add' x y := Prod.ext
        ((congrArg q.symm (map_add i₁.appTop.hom x y)).trans (map_add q.symm _ _))
        (map_add i₂.appTop.hom x y)
      map_smul' c x := Prod.ext
        ((congrArg q.symm ((map_mul i₁.appTop.hom _ _).trans (congrArg (· * _) (he i₁ c)))).trans
          ((map_mul q.symm _ _).trans
            (congrArg (· * _) (q.symm_apply_apply (Ideal.Quotient.mk _ c)))))
        ((map_mul i₂.appTop.hom _ _).trans (congrArg (· * _) (he i₂ c))) }
  exact ⟨.ofBijective ψ ((q.symm.bijective.prodMap Function.bijective_id).comp
    (AlgebraicGeometry.bijective_prod_appTop_of_isCompl i₁ i₂ h))⟩

/-- In the situation of the previous statement, `Fit₀ Γ(A) = Ker(Γ(V) ⟶ Γ(A₁)) · Fit₀ Γ(A₂)`. -/
private theorem AlgebraicGeometry.fittingIdeal_zero_appTop_eq_ker_mul {V A A₁ A₂ : Scheme.{u}}
    [IsAffine V] (s : A ⟶ V) (s₁ : A₁ ⟶ V) (s₂ : A₂ ⟶ V) (i₁ : A₁ ⟶ A) (i₂ : A₂ ⟶ A)
    [IsOpenImmersion i₁] [IsOpenImmersion i₂] (h : IsCompl i₁.opensRange i₂.opensRange)
    (h₁ : i₁ ≫ s = s₁) (h₂ : i₂ ≫ s = s₂) [IsClosedImmersion s₁] :
    letI := s.appTop.hom.toModule
    letI := s₂.appTop.hom.toModule
    ∀ [Module.Finite Γ(V, ⊤) Γ(A, ⊤)] [Module.Finite Γ(V, ⊤) Γ(A₂, ⊤)],
      Module.fittingIdeal (R := Γ(V, ⊤)) (M := Γ(A, ⊤)) 0 =
        RingHom.ker s₁.appTop.hom * Module.fittingIdeal (R := Γ(V, ⊤)) (M := Γ(A₂, ⊤)) 0 := by
  subst h₁ h₂
  let := s.appTop.hom.toModule
  let := (i₂ ≫ s).appTop.hom.toModule
  intro _ _
  obtain ⟨e⟩ := nonempty_linearEquiv_appTop_of_isCompl s i₁ i₂ h
  exact fittingIdeal_zero_eq_mul_of_linearEquiv _ e

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Pieces

variable {X W Z : AlgebraicSpaces B S hS} (φ : W ⟶ X) (τ : Z ⟶ X)

/-- The fibre product `W ×_X Z` is an algebraic space. -/
theorem isAlgebraicSpace_pullback_hom :
    IsAlgebraicSpace B S hS (pullback φ.hom τ.hom) :=
  isAlgebraicSpace_pullback B S hS φ.hom τ.hom W.2 Z.2 X.2

/-- The open subspace of `W ×_X Z` on the open set `T` of points. -/
abbrev fibrePiece (T : Set (points B S hS (pullback φ.hom τ.hom))) (hT : IsOpen T) :
    AlgebraicSpaces B S hS :=
  ⟨(openSubspaceOfPoints B S hS _ T).toFunctor,
    (isOpenSubspace_openSubspaceOfPoints B S hS (isAlgebraicSpace_pullback_hom φ τ) T hT).1⟩

/-- The projection of `fibrePiece` to `W`. -/
abbrev fibrePieceHom (T : Set (points B S hS (pullback φ.hom τ.hom))) (hT : IsOpen T) :
    fibrePiece φ τ T hT ⟶ W :=
  ObjectProperty.homMk ((openSubspaceOfPoints B S hS _ T).ι ≫ pullback.fst φ.hom τ.hom)

end Pieces

section Chart

variable {X W Z : AlgebraicSpaces B S hS} (φ : W ⟶ X)
  (τ : Z ⟶ X) (hτ : yoneda.relativelyRepresentable τ.hom)
  (V : SmallEtale B S hS W.1)

/-- For an étale chart `V` of `W`, the morphism `V ×_X Z ⟶ W ×_X Z`. -/
def chartToFibre :
    yoneda.obj (hτ.pullback (V.1.hom ≫ φ.hom)) ⟶ pullback φ.hom τ.hom :=
  pullback.lift (yoneda.map (hτ.snd (V.1.hom ≫ φ.hom)) ≫ V.1.hom)
    (hτ.fst (V.1.hom ≫ φ.hom)) (by rw [hτ.w, Category.assoc])

/-- The first projection of `chartToFibre`. -/
@[reassoc (attr := simp)]
theorem chartToFibre_fst :
    chartToFibre φ τ hτ V ≫ pullback.fst φ.hom τ.hom =
      yoneda.map (hτ.snd (V.1.hom ≫ φ.hom)) ≫ V.1.hom :=
  pullback.lift_fst _ _ _

/-- The second projection of `chartToFibre`. -/
@[reassoc (attr := simp)]
theorem chartToFibre_snd :
    chartToFibre φ τ hτ V ≫ pullback.snd φ.hom τ.hom = hτ.fst (V.1.hom ≫ φ.hom) :=
  pullback.lift_snd _ _ _

/-- The chart `V ×_X Z` is the base change of `W ×_X Z ⟶ W` along `V ⟶ W`. -/
theorem isPullback_chartToFibre :
    IsPullback (chartToFibre φ τ hτ V) (yoneda.map (hτ.snd (V.1.hom ≫ φ.hom)))
      (pullback.fst φ.hom τ.hom) V.1.hom := by
  refine IsPullback.of_right (h₁₂ := pullback.snd φ.hom τ.hom) (v₁₃ := τ.hom)
    (h₂₂ := φ.hom) ?_ (chartToFibre_fst φ τ hτ V) (IsPullback.of_hasPullback φ.hom τ.hom).flip
  rw [chartToFibre_snd]
  exact hτ.isPullback (V.1.hom ≫ φ.hom)

variable (T : Set (points B S hS (pullback φ.hom τ.hom))) (hT : IsOpen T)
  (hk : yoneda.relativelyRepresentable (fibrePieceHom φ τ T hT).hom)

/-- For an étale chart `V` of `W` and an open subspace `P` of `W ×_X Z`, the morphism `V ×_W P ⟶ V
×_X Z`. -/
def pieceToChart :
    hk.pullback V.1.hom ⟶ hτ.pullback (V.1.hom ≫ φ.hom) :=
  hτ.lift (hk.fst V.1.hom ≫ (openSubspaceOfPoints B S hS _ T).ι ≫ pullback.snd φ.hom τ.hom)
    (hk.snd V.1.hom) (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc,
        ← Category.assoc, ← Category.assoc]
      change (hk.fst V.1.hom ≫ (fibrePieceHom φ τ T hT).hom) ≫ φ.hom = _
      rw [hk.w, Category.assoc])

/-- The morphism `pieceToChart` lies over `V`. -/
@[reassoc (attr := simp)]
theorem pieceToChart_snd :
    pieceToChart φ τ hτ V T hT hk ≫ hτ.snd (V.1.hom ≫ φ.hom) = hk.snd V.1.hom :=
  hτ.lift_snd _ _ _

/-- The morphism `pieceToChart` lies over the inclusion of `P` in `W ×_X Z`. -/
theorem yoneda_map_pieceToChart_chartToFibre :
    yoneda.map (pieceToChart φ τ hτ V T hT hk) ≫ chartToFibre φ τ hτ V =
      hk.fst V.1.hom ≫ (openSubspaceOfPoints B S hS _ T).ι := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, chartToFibre_fst, ← Category.assoc, ← Functor.map_comp,
      pieceToChart_snd, Category.assoc]
    exact (hk.w V.1.hom).symm
  · rw [Category.assoc, chartToFibre_snd, pieceToChart, hτ.lift_fst, Category.assoc]

/-- The chart `V ×_W P` is the base change of `P` along `V ×_X Z ⟶ W ×_X Z`. -/
theorem isPullback_pieceToChart :
    IsPullback (hk.fst V.1.hom) (yoneda.map (pieceToChart φ τ hτ V T hT hk))
      (openSubspaceOfPoints B S hS _ T).ι (chartToFibre φ τ hτ V) := by
  refine IsPullback.of_bot ?_ (yoneda_map_pieceToChart_chartToFibre φ τ hτ V T hT hk).symm
    (isPullback_chartToFibre φ τ hτ V)
  rw [← Functor.map_comp, pieceToChart_snd]
  exact hk.isPullback V.1.hom

/-- The morphism `V ×_W P ⟶ V ×_X Z` is an open immersion of schemes. -/
theorem isOpenImmersion_pieceToChart :
    _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (pieceToChart φ τ hτ V T hT hk)) := by
  have hbc := MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (F := yoneda)
  refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).1 ?_
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_pieceToChart φ τ hτ V T hT hk)
    (isOpenSubspace_openSubspaceOfPoints B S hS (isAlgebraicSpace_pullback_hom φ τ) T hT).2

/-- A point of the scheme `V ×_X Z` is in the image of `V ×_W P` if and only if its image in `W ×_X
Z` is in `T`. -/
theorem mem_range_pieceToChart_iff
    (w : points B S hS (yoneda.obj (hτ.pullback (V.1.hom ≫ φ.hom)))) :
    pointsToScheme B S hS _ w ∈
        Set.range ((BigFppfOver.toScheme B S hS).map (pieceToChart φ τ hτ V T hT hk)) ↔
      pointsMap B S hS _ (chartToFibre φ τ hτ V) w ∈ T := by
  rw [← mem_range_pointsMap_yoneda_map_iff]
  have h := preimage_image_pointsMap_of_isPullback B S hS
    (isPullback_pieceToChart φ τ hτ V T hT hk) Set.univ
  rw [Set.image_univ, Set.preimage_univ, Set.image_univ,
    range_pointsMap_ι_openSubspaceOfPoints] at h
  exact Set.ext_iff.1 h.symm w

end Chart

section Split

variable {X W Z : AlgebraicSpaces B S hS} (φ : W ⟶ X)
  (τ : Z ⟶ X) (hτ : yoneda.relativelyRepresentable τ.hom)
  (V : SmallEtale B S hS W.1)
  (T : Set (points B S hS (pullback φ.hom τ.hom))) (hT : IsClopen T)
  (hk₁ : yoneda.relativelyRepresentable (fibrePieceHom φ τ T hT.isOpen).hom)
  (hk₂ : yoneda.relativelyRepresentable (fibrePieceHom φ τ Tᶜ hT.isClosed.isOpen_compl).hom)

/-- If `T` is open and closed, then the pieces of `T` and of its complement give complementary open
subschemes of the chart `V ×_X Z`. -/
theorem isCompl_opensRange_pieceToChart :
    haveI := isOpenImmersion_pieceToChart φ τ hτ V T hT.isOpen hk₁
    haveI := isOpenImmersion_pieceToChart φ τ hτ V Tᶜ hT.isClosed.isOpen_compl hk₂
    IsCompl ((BigFppfOver.toScheme B S hS).map (pieceToChart φ τ hτ V T hT.isOpen hk₁)).opensRange
      ((BigFppfOver.toScheme B S hS).map
        (pieceToChart φ τ hτ V Tᶜ hT.isClosed.isOpen_compl hk₂)).opensRange := by
  have := isOpenImmersion_pieceToChart φ τ hτ V T hT.isOpen hk₁
  have := isOpenImmersion_pieceToChart φ τ hτ V Tᶜ hT.isClosed.isOpen_compl hk₂
  have key : ∀ a, (a ∈ Set.range ((BigFppfOver.toScheme B S hS).map
      (pieceToChart φ τ hτ V T hT.isOpen hk₁)) ↔
      a ∉ Set.range ((BigFppfOver.toScheme B S hS).map
        (pieceToChart φ τ hτ V Tᶜ hT.isClosed.isOpen_compl hk₂))) := by
    intro a
    obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS _ a
    rw [mem_range_pieceToChart_iff, mem_range_pieceToChart_iff, Set.mem_compl_iff, not_not]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro a ha
    exact ((key a).1 ha.1 ha.2).elim
  · rw [codisjoint_iff, eq_top_iff]
    intro a _
    exact (em (a ∈ Set.range ((BigFppfOver.toScheme B S hS).map
      (pieceToChart φ τ hτ V Tᶜ hT.isClosed.isOpen_compl hk₂)))).symm.imp (key a).2 id

end Split

section Fitting

variable {X W Z : AlgebraicSpaces B S hS}

/-- The direct image `f_* 𝒪_Z` along a finite morphism `f : Z ⟶ X`. -/
abbrev finiteDirectImageUnit (f : Z ⟶ X) (hf : IsFinite B S hS f.hom) :
    Modules.{u, u} B S hS X.1 X.2 :=
  (smallBaseChangeModulePushforward B S hS f
    (relativelyRepresentable_hom_of_isFinite B S hS f hf)).obj
      (SheafOfModules.unit (smallEtaleRingSheaf B S hS Z.1 Z.2))

/-- On an affine étale chart, the sections of `f_* 𝒪_Z` are a finite module. -/
theorem moduleFinite_sections_finiteDirectImageUnit (f : Z ⟶ X)
    (hf : IsFinite B S hS f.hom) (A : SmallEtale B S hS X.1)
    (hA : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj A)) :
    Module.Finite (chartRing B S hS X.1 X.2 A) ((finiteDirectImageUnit f hf).val.obj (op A)) :=
  moduleFinite_sections_smallBaseChangeModulePushforward B S hS f
    (relativelyRepresentable_hom_of_isFinite B S hS f hf) _ hf A hA (Module.Finite.self _)

/-- If `f` is finite and of finite presentation, then the sections of `f_* 𝒪_Z` on an affine étale
chart are a module of finite presentation. -/
theorem moduleFinitePresentation_sections_finiteDirectImageUnit (f : Z ⟶ X)
    (hf : IsFinite B S hS f.hom) (hfp : IsFinitePresentation B S hS f.hom)
    (A : SmallEtale B S hS X.1)
    (hA : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj A)) :
    Module.FinitePresentation (chartRing B S hS X.1 X.2 A)
      ((finiteDirectImageUnit f hf).val.obj (op A)) := by
  set hr := relativelyRepresentable_hom_of_isFinite B S hS f hf
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj A.1.left) := hA
  have : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map (hr.snd A.1.hom)) :=
    isFinite_toScheme_smallBaseChange_snd B S hS f hr hf A
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (hr.pullback A.1.hom)) :=
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map (hr.snd A.1.hom))
  have : _root_.AlgebraicGeometry.LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map (hr.snd A.1.hom)) :=
    hfp.1 _ _ (hr.fst A.1.hom) A.1.hom (hr.snd A.1.hom)
      ((smallBaseChange B S hS f hr).obj A).2 A.2 (hr.w A.1.hom).symm
  let := ((BigFppfOver.toScheme B S hS).map (hr.snd A.1.hom)).appTop.hom.toAlgebra
  have : Module.Finite Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj (hr.pullback A.1.hom), ⊤) :=
    Scheme.Hom.finite_appTop _
  have : Algebra.FinitePresentation Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj (hr.pullback A.1.hom), ⊤) :=
    Scheme.Hom.finitePresentation_appTop _
  exact Module.FinitePresentation.of_finite_of_finitePresentation
    Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj (hr.pullback A.1.hom), ⊤)

/-- The direct image `f_* 𝒪_Z` is cartesian on affine étale charts. -/
theorem isCartesianOnAffineCharts_finiteDirectImageUnit (f : Z ⟶ X)
    (hf : IsFinite B S hS f.hom) :
    IsCartesianOnAffineCharts (finiteDirectImageUnit f hf) :=
  isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 _
    (isQuasicoherentOnSite_smallBaseChangeModulePushforward B S hS f hf _
      (SheafOfModules.isQuasicoherentOnSite_unit _))

/-- On an affine étale chart `V` of `X`, the sections of `Fit₀(f_* 𝒪_Z)` are `Fit₀` of the functions
on `V ×_X Z`, as a module over the functions on `V`. -/
private theorem fittingIdeal_finiteDirectImageUnit_obj (f : Z ⟶ X) (hf : IsFinite B S hS f.hom)
    {V : SmallEtale B S hS X.1}
    (hV : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    letI := ((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_hom_of_isFinite B S hS f hf).snd V.1.hom)).appTop.hom.toModule
    haveI : Module.Finite Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj
          ((relativelyRepresentable_hom_of_isFinite B S hS f hf).pullback V.1.hom), ⊤) :=
      moduleFinite_sections_finiteDirectImageUnit f hf V hV
    (fittingIdeal B S hS X.1 X.2 (finiteDirectImageUnit f hf) 0).obj (op V) =
      _root_.Module.fittingIdeal (R := Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤))
        (M := Γ((BigFppfOver.toScheme B S hS).obj
          ((relativelyRepresentable_hom_of_isFinite B S hS f hf).pullback V.1.hom), ⊤)) 0 :=
  fittingIdeal_obj_eq_fittingIdealOnChart _ (isCartesianOnAffineCharts_finiteDirectImageUnit f hf)
    (fun A hA ↦ moduleFinite_sections_finiteDirectImageUnit f hf A hA) 0 hV

/-- Let `W ×_X Z` be the disjoint union of `P₁` and `P₂`, with `P₁ ⟶ W` a closed immersion with
ideal `I`.  On an affine étale chart of `W`, the inverse image of `Fit₀(τ_* 𝒪_Z)` is the product of
`I` and `Fit₀` of the direct image of `𝒪` along `P₂ ⟶ W`. -/
theorem chartSectionsIdeal_etaleIdealRestrict_fittingIdeal_eq_mul (φ : W ⟶ X)
    (hφ : IsEtale B S hS φ.hom) (τ : Z ⟶ X) (hτ : IsFinite B S hS τ.hom)
    (T : Set (points B S hS (pullback φ.hom τ.hom))) (hT : IsClopen T)
    (he₁ : IsClosedImmersion B S hS (fibrePieceHom φ τ T hT.isOpen).hom)
    (he₂ : IsFinite B S hS (fibrePieceHom φ τ Tᶜ hT.isClosed.isOpen_compl).hom)
    (V : SmallEtale B S hS W.1)
    (hV : IsAffine ((SmallEtale.toOver B S hS W.1 ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    chartSectionsIdeal B S hS W (etaleIdealRestrict B S hS φ hφ
        (fittingIdeal B S hS X.1 X.2 (finiteDirectImageUnit τ hτ) 0)) V =
      chartSectionsIdeal B S hS W (kernelIdealSheaf B S hS (fibrePieceHom φ τ T hT.isOpen)) V *
        chartSectionsIdeal B S hS W (fittingIdeal B S hS W.1 W.2
          (finiteDirectImageUnit (fibrePieceHom φ τ Tᶜ hT.isClosed.isOpen_compl) he₂) 0) V := by
  let hr := relativelyRepresentable_hom_of_isFinite B S hS τ hτ
  let hk₂ := relativelyRepresentable_hom_of_isFinite B S hS _ he₂
  let VX := (smallEtalePostcomp B S hS φ hφ).obj V
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left) := hV
  have := isOpenImmersion_pieceToChart φ τ hr V T hT.isOpen he₁.rep
  have := isOpenImmersion_pieceToChart φ τ hr V Tᶜ hT.isClosed.isOpen_compl hk₂
  have : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (he₁.rep.snd V.1.hom)) := he₁.property_snd V.1.hom
  let := ((BigFppfOver.toScheme B S hS).map (hr.snd (V.1.hom ≫ φ.hom))).appTop.hom.toModule
  let := ((BigFppfOver.toScheme B S hS).map (hk₂.snd V.1.hom)).appTop.hom.toModule
  have : Module.Finite Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj (hr.pullback (V.1.hom ≫ φ.hom)), ⊤) :=
    moduleFinite_sections_finiteDirectImageUnit τ hτ VX hV
  have : Module.Finite Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj (hk₂.pullback V.1.hom), ⊤) :=
    moduleFinite_sections_finiteDirectImageUnit _ he₂ V hV
  have key := AlgebraicGeometry.fittingIdeal_zero_appTop_eq_ker_mul _
    ((BigFppfOver.toScheme B S hS).map (he₁.rep.snd V.1.hom)) _ _ _
    (isCompl_opensRange_pieceToChart φ τ hr V T hT he₁.rep hk₂)
    (by rw [← Functor.map_comp, pieceToChart_snd]) (by rw [← Functor.map_comp, pieceToChart_snd])
  exact ((chartSectionsIdeal_etaleIdealRestrict B S hS φ hφ _ V).trans
    ((fittingIdeal_finiteDirectImageUnit_obj τ hτ (V := VX) hV).trans key)).trans (congrArg₂ (· * ·)
      (ker_structureSharp_app_eq_ker_appTop B S hS _ he₁.rep V).symm
      (fittingIdeal_finiteDirectImageUnit_obj _ he₂ hV).symm)

end Fitting

end AlgebraicGeometry.Space

end
