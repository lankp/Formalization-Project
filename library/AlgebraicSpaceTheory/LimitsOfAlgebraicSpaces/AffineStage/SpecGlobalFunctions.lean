/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineStage/SpecGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, documentation and imports revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.AffineViewOverIntegers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineOverBaseDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitEqualizerPresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSectionsColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemEtalePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentSituationGlobalFunctionsDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentSituationMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsColimit
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemePointsUnit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.InverseSystemSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpecGlobalFunctionsTerminalIso
public import Preliminaries.CommutativeAlgebra.Etale.DirectedColimitEtaleStage
public import Preliminaries.CommutativeAlgebra.Etale.DirectedColimitPresentation
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Global functions and spectra of affine algebraic spaces

Restriction of global functions to an affine surjective étale chart; the rings of global functions
of a system of algebraic spaces in the universe of the site; an affine algebraic space as the
spectrum of its global functions; polynomial presentations at a later stage of a directed system of
rings.

## Main results

* `AlgebraicGeometry.Space.hom_ext_of_etale_surjective_chart`: a morphism from an algebraic space to
  a sheaf is determined by its restriction to a surjective étale chart.
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A surjective étale morphism of affine schemes induces an étale homomorphism on global functions
which is surjective on spectra. -/
private theorem etale_appTop_and_surjective_comap {Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
    (g : Y ⟶ Z) (hg : AlgebraicGeometry.Etale g) (hs : AlgebraicGeometry.Surjective g) :
    RingHom.Etale g.appTop.hom ∧ Function.Surjective (PrimeSpectrum.comap g.appTop.hom) := by
  refine ⟨HasRingHomProperty.appTop (@AlgebraicGeometry.Etale.{u}) _ hg, ?_⟩
  have h : AlgebraicGeometry.Surjective (Y.isoSpec.hom ≫ Spec.map g.appTop) := by
    rw [Scheme.isoSpec_hom_naturality]
    infer_instance
  exact (AlgebraicGeometry.Surjective.of_comp Y.isoSpec.hom (Spec.map g.appTop)).surj

/-- Over a terminal base scheme, let `X` be an affine algebraic space, let `A` be a model in
`Type u` of its ring of global functions and let `V` be an affine surjective étale chart of `X`.
Then the restriction `A ⟶ Γ(V, 𝒪_V)` is étale and surjective on spectra. -/
theorem etale_globalFunctionsChartRestriction (hterminal : IsTerminal S)
    (X : AlgebraicSpaces B S hS) (M : GlobalFunctionsModel B S hS X.obj)
    (hX : IsAffineSpace B S hS X.obj) (V : SmallEtale B S hS X.obj)
    (hVaff : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.obj).obj V)))
    (hVsurj : IsSurjective B S hS V.obj.hom) :
    RingHom.Etale ((globalFunctionsChartRestriction B S hS X V).comp M.equiv.toRingHom) ∧
      Function.Surjective (PrimeSpectrum.comap
        ((globalFunctionsChartRestriction B S hS X V).comp M.equiv.toRingHom)) := by
  have := hVaff
  let ZA := specGlobalFunctions B S hS X M hterminal
  let t := toSpecGlobalFunctions B S hS X M hterminal
  have : IsIso t := isIso_toSpecGlobalFunctions B S hS hterminal X M hX
  have : IsIso t.hom := inferInstance
  let g : (SmallEtale.toOver B S hS X.obj).obj V ⟶ ZA := yoneda.preimage (V.obj.hom ≫ t.hom)
  have hg : yoneda.map g = V.obj.hom ≫ t.hom := yoneda.map_preimage _
  have hgTop : ((BigFppfOver.toScheme B S hS).map g).appTop =
      CommRingCat.ofHom (((globalFunctionsChartRestriction B S hS X V).comp
        M.equiv.toRingHom).comp (Scheme.ΓSpecIso M.ring).hom.hom) := by
    have h : (BigFppfOver.toScheme B S hS).map g = affineChartMap B S hS X ZA hterminal
        (specGlobalFunctionsGamma B S hS X M hterminal) V := by
      rw [← pullbackToGlobalFunctions_toSpecGlobalFunctions B S hS X M hterminal,
        affineChartMap_eq_pullback B S hS X ZA hterminal t V]
    exact (congrArg Scheme.Hom.appTop h).trans (affineChartMap_appTop B S hS X ZA hterminal _ V)
  have hEt : IsEtale B S hS (yoneda.map g) := hg ▸
    isEtale_comp B S hS ((isEtale_iff_presheaf_of_yoneda B S hS V.obj.hom).2 V.property)
      (isEtale_of_isIso B S hS t.hom)
  have hSu : IsSurjective B S hS (yoneda.map g) := hg ▸
    isSurjective_comp B S hS hVsurj (isSurjective_of_isIso B S hS t.hom)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ZA) := inferInstanceAs (IsAffine (Spec M.ring))
  obtain ⟨h₁, h₂⟩ := etale_appTop_and_surjective_comap ((BigFppfOver.toScheme B S hS).map g)
    ((presheaf_yoneda_map_etale_iff B S hS g).1 ((isEtale_iff_presheaf_of_yoneda B S hS _).1 hEt))
    (surjective_of_surjective_pointsMap_yoneda_map B S hS g hSu)
  rw [hgTop] at h₁ h₂
  exact ⟨(RingHom.Etale.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso M.ring).hom _).1 h₁,
    Function.Surjective.of_comp_left (f := PrimeSpectrum.comap (Scheme.ΓSpecIso M.ring).hom.hom) h₂
      (Spec.map (Scheme.ΓSpecIso M.ring).hom).homeomorph.injective⟩

/-! ### Models of the rings of global functions of a descent situation -/

section ModelSystem

variable {B S hS} {I : Type u} [Preorder I]
  [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS I)

/-- The isomorphism from the model in `Type u` of the ring of global functions of a stage to that
ring. -/
def stageModelEquiv (i : I) :
    globalFunctionsModel B S hS (D.stage i) ≃+* globalFunctions' B S hS (D.stage i).obj :=
  globalFunctionsModelEquiv B S hS (D.stage i)

/-- The isomorphism from the model in `Type u` of the ring of global functions of the limit to that
ring. -/
def limitModelEquiv :
    globalFunctionsModel B S hS D.limitSpace ≃+* globalFunctions' B S hS D.limitSpace.obj :=
  globalFunctionsModelEquiv B S hS D.limitSpace

/-- The models in `Type u` of the rings of global functions of the stages form a directed system. -/
theorem directedSystem_globalFunctionsModel :
    DirectedSystem (fun i : I ↦ globalFunctionsModel B S hS (D.stage i))
      (fun i j (h : i ≤ j) x ↦ (stageModelEquiv D j).symm
        (globalFunctionsMap B S hS (D.transition h) (stageModelEquiv D i x))) := by
  constructor
  · intro i x
    have hid : D.transition (le_refl i) = 𝟙 (D.stage i) := by
      apply CategoryTheory.ObjectProperty.hom_ext
      change D.system.map (CategoryTheory.homOfLE (le_refl i)).op = _
      rw [Subsingleton.elim (CategoryTheory.homOfLE (le_refl i)).op (𝟙 (op i)),
        D.system.map_id]
      rfl
    change (stageModelEquiv D i).symm
      (globalFunctionsMap B S hS (D.transition (le_refl i)) _) = x
    rw [hid, globalFunctionsMap_id]
    exact (stageModelEquiv D i).symm_apply_apply x
  · intro k j i hij hjk x
    simp only [RingEquiv.apply_symm_apply]
    rw [← RingHom.comp_apply, ← globalFunctionsMap_comp, D.transition_comp hij hjk]


end ModelSystem

/-! ### Chart restriction against pullback of global functions -/

section ChartRestrictionCoherence

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : V ⟶ U` be a morphism of algebraic spaces, `W` an étale chart of `V`, `W'` an étale
chart of `U`, and `c : W ⟶ W'` a morphism over `f`. The restriction to `W` of the pullback along `f`
of a global function on `U` is the pullback along `c` of its restriction to `W'`. -/
theorem globalFunctionsChartRestriction_globalFunctionsMap
    {U V : AlgebraicSpaces B S hS} (f : V ⟶ U) (W : SmallEtale B S hS V.obj)
    (W' : SmallEtale B S hS U.obj) (c : W.obj.left ⟶ W'.obj.left)
    (hc : yoneda.map c ≫ W'.obj.hom = W.obj.hom ≫ f.hom)
    (s : globalFunctions B S hS U.obj) :
    globalFunctionsChartRestriction B S hS V W (globalFunctionsMap B S hS f s)
      = ((BigFppfOver.toScheme B S hS).map c).appTop.hom
          (globalFunctionsChartRestriction B S hS U W' s) :=
  globalFunctionsMap_val_of_chartHom B S hS f s W W' (CostructuredArrow.homMk c hc)

end ChartRestrictionCoherence

/-! ### The identification of an affine algebraic space with the spectrum of its functions -/

section SpecIdentification

/-- On global functions, the morphism `Y ⟶ Spec A` attached to a homomorphism `A ⟶ Γ(Y, 𝒪_Y)` is
that homomorphism. -/
theorem specMapOfGlobalHom_appTop {Y : Scheme.{u}} (A : Type u) [CommRing A]
    (ψ : A →+* Γ(Y, ⊤)) :
    (specMapOfGlobalHom A ψ).appTop
      = (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ CommRingCat.ofHom ψ := by
  have h1 : (specMapOfGlobalHom A ψ).appTop
      = (Spec.map (CommRingCat.ofHom ψ)).appTop ≫ (Scheme.ΓSpecIso Γ(Y, ⊤)).hom := by
    rw [specMapOfGlobalHom, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
  exact h1.trans (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ))

/-- The morphism to a spectrum attached to a homomorphism into the global functions, composed with
the spectrum of a homomorphism of the coefficients. -/
theorem specMapOfGlobalHom_comp_Spec_map {Y : Scheme.{u}} (A A' : Type u) [CommRing A]
    [CommRing A'] (ψ : A →+* Γ(Y, ⊤)) (φ : A' →+* A) :
    specMapOfGlobalHom A ψ ≫ Spec.map (CommRingCat.ofHom φ)
      = specMapOfGlobalHom A' (ψ.comp φ) := by
  rw [specMapOfGlobalHom, specMapOfGlobalHom, Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `X` be an affine algebraic space over a terminal base scheme and `A` a ring in `Type u`
identified with the global functions of `X`, whose spectrum lies in the site. There is an
isomorphism `X ⟶ Spec A` of presheaves whose restriction to every étale chart `V` is the morphism
attached to `A ⟶ Γ(V, 𝒪_V)` ([Stacks Project, Tag 05Z1]). -/
theorem exists_isIso_specMapOfGlobalHom_of_isAffineSpace (hterminal : IsTerminal S)
    (X : AlgebraicSpaces B S hS) (A : Type u) [CommRing A]
    (hA : B.Contains (Spec (CommRingCat.of A)))
    (e : A ≃+* globalFunctions B S hS X.obj) (hX : IsAffineSpace B S hS X.obj) :
    ∃ p : X.obj ⟶ schemePoints B S hS (Spec (CommRingCat.of A)), IsIso p ∧
      ∀ V : SmallEtale B S hS X.obj, yonedaEquiv (V.obj.hom ≫ p)
        = specMapOfGlobalHom A
            ((globalFunctionsChartRestriction B S hS X V).comp e.toRingHom) := by
  set M : GlobalFunctionsModel B S hS X.obj := ⟨CommRingCat.of A, hA, e⟩ with hM
  refine ⟨(affineSpaceIsoSchemePoints B S hS hterminal X M hX).hom, inferInstance, fun V ↦ ?_⟩
  change yonedaEquiv (V.obj.hom ≫ (toSpecGlobalFunctions B S hS X M hterminal).hom ≫
      schemePointsUnit B S hS (specGlobalFunctions B S hS X M hterminal))
    = specMapOfGlobalHom A ((globalFunctionsChartRestriction B S hS X V).comp e.toRingHom)
  set gmap := yoneda.preimage (V.obj.hom ≫ (toSpecGlobalFunctions B S hS X M hterminal).hom)
    with hgmapdef
  have hgmapY : yoneda.map gmap
      = V.obj.hom ≫ (toSpecGlobalFunctions B S hS X M hterminal).hom := yoneda.map_preimage _
  have hstep : V.obj.hom ≫ (toSpecGlobalFunctions B S hS X M hterminal).hom ≫
        schemePointsUnit B S hS (specGlobalFunctions B S hS X M hterminal)
      = yoneda.map gmap ≫
        schemePointsUnit B S hS (specGlobalFunctions B S hS X M hterminal) :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun t ↦ t ≫
        schemePointsUnit B S hS (specGlobalFunctions B S hS X M hterminal)) hgmapY.symm)
  have hu : yonedaEquiv (yoneda.map gmap ≫
        schemePointsUnit B S hS (specGlobalFunctions B S hS X M hterminal))
      = (BigFppfOver.toScheme B S hS).map gmap := by
    rw [← commSq_schemePointsUnit B S hS gmap, yonedaEquiv_comp_schemePointsMap,
      yonedaEquiv_schemePointsUnit]
    exact Category.id_comp _
  refine (congrArg yonedaEquiv hstep).trans (hu.trans ?_)
  refine ext_of_isAffine ?_
  refine Eq.trans ?_ (specMapOfGlobalHom_appTop A
    ((globalFunctionsChartRestriction B S hS X V).comp e.toRingHom)).symm
  refine CommRingCat.hom_ext (RingHom.ext fun t ↦ ?_)
  exact (toSpecGlobalFunctions_chart B S hS X M hterminal V t).symm

/-- Over a terminal base, the morphism from an affine object of the site to the functor of points of
a spectrum attached to a bijective homomorphism into its global functions is an isomorphism. -/
theorem isIso_yonedaEquiv_symm_specMapOfGlobalHom (hterminal : IsTerminal S)
    (W : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]
    (A : Type u) [CommRing A]
    (χ : A →+* Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) (hχ : Function.Bijective χ) :
    IsIso (yonedaEquiv.symm (specMapOfGlobalHom A χ) :
      yoneda.obj W ⟶ schemePoints B S hS (Spec (CommRingCat.of A))) := by
  have : IsIso (CommRingCat.ofHom χ) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom χ)).mpr hχ
  have : IsIso (specMapOfGlobalHom A χ) := by
    rw [specMapOfGlobalHom]
    infer_instance
  have : IsIso (schemePointsUnit B S hS W) := isIso_schemePointsUnit B S hS hterminal W
  rw [← schemePointsUnit_comp_schemePointsMap B S hS W
    (yonedaEquiv.symm (specMapOfGlobalHom A χ)), Equiv.apply_symm_apply]
  infer_instance

end SpecIdentification

/-! ### A polynomial presentation at a later stage of a directed system of rings -/

section PresentationStage

/-- The relations of a polynomial presentation lie in the preimage, along the base change of
coefficients, of the relations of the base-changed presentation. -/
theorem span_range_le_comap_map_span_range {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) {n : ℕ} (g : Fin n → MvPolynomial (Fin n) R) :
    Ideal.span (Set.range g) ≤
      Ideal.comap (MvPolynomial.map φ)
        (Ideal.span (Set.range fun k ↦ MvPolynomial.map φ (g k))) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact Ideal.mem_comap.mpr (Ideal.subset_span (Set.mem_range_self (f := fun k ↦
    MvPolynomial.map φ (g k)) k))

/-- Surjectivity on spectra of a polynomial presentation is stable under base change of the
coefficients. -/
theorem surjective_comap_presentationStructureHom_map {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) {n : ℕ} (g : Fin n → MvPolynomial (Fin n) R)
    (hsurj : Function.Surjective
      (PrimeSpectrum.comap (presentationStructureHom g))) :
    Function.Surjective (PrimeSpectrum.comap
      (presentationStructureHom fun k ↦ MvPolynomial.map φ (g k))) := by
  have hpb := ((isPushout_presentationAlgebra_baseChange φ g
    (span_range_le_comap_map_span_range φ g)).op).map Scheme.Spec
  have hS : AlgebraicGeometry.Surjective
      (Spec.map (CommRingCat.ofHom (presentationStructureHom g))) := ⟨hsurj⟩
  have hT : AlgebraicGeometry.Surjective
      (Spec.map (CommRingCat.ofHom
        (presentationStructureHom fun k ↦ MvPolynomial.map φ (g k)))) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hpb hS
  exact hT.surj

variable {ι : Type*} [Preorder ι] {G : ι → Type u} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j}

/-- If a polynomial presentation over a stage of a directed system of rings is étale, then so is its
base change to a later stage. -/
theorem etale_presentationAlgebra_map_of_le {i j : ι} (h : i ≤ j) {n : ℕ}
    (q : Fin n → MvPolynomial (Fin n) (G i))
    (hetale : Algebra.Etale (G i)
      (MvPolynomial (Fin n) (G i) ⧸ Ideal.span (Set.range q))) :
    Algebra.Etale (G j) (MvPolynomial (Fin n) (G j) ⧸
      Ideal.span (Set.range fun k ↦ MvPolynomial.map (f i j h) (q k))) := by
  let := (f i j h).toAlgebra
  have := hetale
  obtain ⟨ebc⟩ := MvPolynomial.nonempty_quotientSpanEquiv_tensor_of_le (f := f) h q
  exact Algebra.Etale.of_equiv ebc

end PresentationStage

/-! ### The coordinates of a presentation read through an algebra isomorphism -/

section Coordinates

/-- If `R` is an `A`-algebra isomorphic to `A[x₁, …, xₙ]/(g₁, …, gₙ)`, then the images in `R` of the
classes of the variables satisfy the relations `g`. -/
theorem eval₂_mk_X_eq_zero {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) A)
    (e : R ≃ₐ[A] MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range g)) (l : Fin n) :
    MvPolynomial.eval₂ (algebraMap A R)
        (fun k ↦ e.symm (Ideal.Quotient.mk (Ideal.span (Set.range g)) (MvPolynomial.X k)))
        (g l) = 0 := by
  have hcomp : (MvPolynomial.eval₂Hom (algebraMap A R)
          (fun k ↦ e.symm (Ideal.Quotient.mk (Ideal.span (Set.range g)) (MvPolynomial.X k))) :
          MvPolynomial (Fin n) A →+* R)
      = (e.symm : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range g)) →ₐ[A] R).toRingHom.comp
          (Ideal.Quotient.mk (Ideal.span (Set.range g))) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun k ↦ ?_)
    · have h1 : (MvPolynomial.eval₂Hom (algebraMap A R)
            (fun k ↦ e.symm (Ideal.Quotient.mk (Ideal.span (Set.range g)) (MvPolynomial.X k))) :
            MvPolynomial (Fin n) A →+* R) (MvPolynomial.C a) = algebraMap A R a := by simp
      rw [h1, RingHom.comp_apply]
      exact (AlgEquiv.commutes e.symm a).symm
    · simp
  refine (RingHom.congr_fun hcomp (g l)).trans ?_
  change e.symm (Ideal.Quotient.mk (Ideal.span (Set.range g)) (g l)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self (f := g) l)),
    map_zero]

end Coordinates

/-- The homomorphism out of a presentation given by the coordinates of an algebra isomorphism onto
the presented algebra is bijective. -/
theorem bijective_coordinateHom_of_algEquiv {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] {n : ℕ} {g g₀ : Fin n → MvPolynomial (Fin n) A}
    (e : R ≃ₐ[A] MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range g₀)) (hg : g₀ = g)
    (h : Fin n → R)
    (hh : ∀ k, h k = e.symm (Ideal.Quotient.mk (Ideal.span (Set.range g₀)) (MvPolynomial.X k)))
    (hrel : ∀ l, MvPolynomial.eval₂ (algebraMap A R) h (g l) = 0) :
    Function.Bijective (coordinateHom g (algebraMap A R) h hrel) := by
  subst hg
  have hco : coordinateHom g₀ (algebraMap A R) h hrel
      = (e.symm : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range g₀)) →ₐ[A] R).toRingHom := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun k ↦ ?_))
    · exact (RingHom.congr_fun
        (coordinateHom_comp_presentationStructureHom g₀ (algebraMap A R) h hrel) a).trans
        (AlgEquiv.commutes e.symm a).symm
    · exact (coordinateHom_mk_X g₀ (algebraMap A R) h hrel k).trans (hh k)
  rw [hco]
  exact e.symm.bijective

/-! ### Morphisms out of an algebraic space are determined on a surjective étale chart -/

section HomExt

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism from an algebraic space to a sheaf is determined by its restriction to a surjective
étale chart. -/
theorem hom_ext_of_etale_surjective_chart {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G)
    {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ F)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a)
    {u v : F ⟶ G} (h : a ≫ u = a ≫ v) : u = v := by
  classical
  have hrep : yoneda.relativelyRepresentable a := hF.diagonal_representable.of_diag a
  obtain ⟨hRsh, hUsh, hc⟩ := isCoequalizer_of_surjectiveEtale B S hS a
    (hrep.fst' a) (hrep.snd a) (hrep.isPullback' a) hF hsurj hetale
  have hco := Classical.choice hc
  refine congrArg (fun k : (⟨F, hF.isSheaf⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶
    ⟨G, hG⟩ ↦ k.hom) (Cofork.IsColimit.hom_ext hco ?_)
  exact Sheaf.hom_ext h

end HomExt

end AlgebraicGeometry.Space

end
