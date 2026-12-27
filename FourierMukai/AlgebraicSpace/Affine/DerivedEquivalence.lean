/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Affine.SupportedComparison
public import FourierMukai.AlgebraicSpace.ZariskiSite.Modules
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.SchemeCoherentDerivedHom
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAffineDerivedTensor

/-!
# The derived category of a ring and the complexes with quasi-coherent cohomology

Let `X` be an affine scheme with ring of global functions `A`, regarded as an algebraic space. The
functor `Φ : M ↦ Lε_X^*(M^~)` is an equivalence `D(A) ≌ D_qc(X)` with quasi-inverse `RΓ(X, -)`. It
is compatible with derived tensor products, and it determines the cohomology of an object of
`D_qc(X)`. If `A` is Noetherian, it relates finitely generated and coherent modules.

## Main definitions

* `FourierMukai.AlgebraicSpace.Affine.derivedSections`: the functor `RΓ(X, -) : D(X) ⥤ D(A)`.
* `FourierMukai.AlgebraicSpace.Affine.derivedAssociatedAdjunction`: the adjunction `Φ ⊣ RΓ(X, -)`.

## Main results

* `FourierMukai.AlgebraicSpace.Affine.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit`: the
  equivalence.
* `FourierMukai.AlgebraicSpace.Affine.nonempty_derivedAssociated_iso`: `Φ` is `M ↦ Lε_X^*(M^~)`.
* `FourierMukai.AlgebraicSpace.Affine.nonempty_tensor_comp_derivedAssociated_iso`: derived tensor
  products.
* `FourierMukai.AlgebraicSpace.Affine.nonempty_homology_iso`: cohomology.
* `FourierMukai.AlgebraicSpace.Affine.subsingleton_cohomology_of_pos`: the higher cohomology of
  quasi-coherent modules is zero.
* `FourierMukai.AlgebraicSpace.Affine.isEquivalenceOn_boundedCoh_and_dminusCoh`: coherent
  cohomology.

## References

* [Lan26m] P. Lank, Lemma 2.6.
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open FourierMukai.CategoricalPreliminaries FourierMukai.Equivalence FourierMukai.Mates
open FourierMukai.IntegralTransform Stacks.DerivedCategoryComparisons

namespace FourierMukai.AlgebraicSpace.Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  [IsAffine ((toScheme B S hS).obj U)]

/-- The associated-module functor `M ↦ ε_X^*(M^~)` preserves finite limits: AxiomMath's
`preservesFiniteLimits_representedAffineAssociated`. -/
instance preservesFiniteLimits_associated : PreservesFiniteLimits (associated U) :=
  preservesFiniteLimits_representedAffineAssociated B S hS U

/-! ### The equivalence -/

/-- The functor `RΓ(X, -) : D(X) ⥤ D(A)` of an affine scheme `X` with ring of global functions `A`:
AxiomMath's `representedAffineDerivedSections`, the right derived functor of `Γ(X, -)`. -/
def derivedSections :
    D B S hS (space U) ⥤ DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) :=
  representedAffineDerivedSections B S hS U

/-- The adjunction `Φ ⊣ RΓ(X, -)`: AxiomMath's `representedAffineDerivedAdjunction`. -/
def derivedAssociatedAdjunction : derivedAssociated U ⊣ derivedSections U :=
  representedAffineDerivedAdjunction B S hS U

/-- **Lemma 2.6** (`lem:sites-affine`), (1), the equivalence: the functor `Φ : M ↦ Lε_X^*(M^~)`
induces an equivalence `D(A) ⥤ D_qc(X)` with quasi-inverse `RΓ(X, -)`: the unit of
`Φ ⊣ RΓ(X, -)` is an isomorphism, and the counit is one on `D_qc(X)`. This is AxiomMath's
`representedAffineDerivedEquivalence` ([Stacks, Tag 06Z0]). The ring `A` is the ring of global
functions of the affine scheme `X`.

Source statement: "The functor $M \mapsto \mathbf{L}\varepsilon_X^\ast\widetilde{M}$ induces an
equivalence $D(A) \to D_{\operatorname{qc}}(X)$ with quasi-inverse
$\mathbf{R}\Gamma(X, -)$. [...]" -/
@[paper Lan26m "lem:sites-affine-equivalence"]
theorem isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit :
    IsEquivalenceOn ⊤ (Dqc (space U)) (derivedAssociated U) ∧
      (∀ M, IsIso ((derivedAssociatedAdjunction U).unit.app M)) ∧
      ∀ E, Dqc (space U) E → IsIso ((derivedAssociatedAdjunction U).counit.app E) := by
  have hunit (M) : IsIso ((derivedAssociatedAdjunction U).unit.app M) :=
    have := isIso_representedAffineDerivedAdjunction_unit B S hS U
    inferInstanceAs (IsIso ((representedAffineDerivedAdjunction B S hS U).unit.app M))
  have hcounit (E) (hE : Dqc (space U) E) :
      IsIso ((derivedAssociatedAdjunction U).counit.app E) :=
    isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE
  refine ⟨isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_bijective
    (fun M _ ↦ dqc_derivedAssociated U M) fun M N _ _ ↦
      (fullyFaithfulDerivedAssociated U).map_bijective M N) fun E hE ↦ ?_, hunit, hcounit⟩
  have := hcounit E hE
  exact ⟨_, trivial, ⟨(asIso ((derivedAssociatedAdjunction U).counit.app E)).symm⟩⟩

/-- The functor on derived categories induced by a composite of three exact functors is the
composite of the induced functors. -/
private def mapDerivedCategoryIsoCompComp {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Category* C₄] [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    [HasDerivedCategory C₄]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H : C₃ ⥤ C₄) (K : C₁ ⥤ C₄)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K] (e : K ≅ F ⋙ G ⋙ H) :
    K.mapDerivedCategory ≅
      F.mapDerivedCategory ⋙ G.mapDerivedCategory ⋙ H.mapDerivedCategory :=
  have := comp_preservesFiniteLimits G H
  have := comp_preservesFiniteColimits G H
  have := comp_preservesFiniteLimits F (G ⋙ H)
  have := comp_preservesFiniteColimits F (G ⋙ H)
  mapDerivedCategoryIsoOfNatIso K (F ⋙ G ⋙ H) e ≪≫ mapDerivedCategoryCompIso F (G ⋙ H) ≪≫
    Functor.isoWhiskerLeft _ (mapDerivedCategoryCompIso G H)

/-- **Lemma 2.6** (`lem:sites-affine`), (1), the functor: the functor `Φ` is the composite of
`M ↦ M^~`, from `D(A)` to the derived category of modules on `(Spec A)_Zar`, of the derived pullback
along the isomorphism `X ≅ Spec A`, and of `Lε_X^*`.

Source statement: "The functor $M \mapsto \mathbf{L}\varepsilon_X^\ast\widetilde{M}$ [...]" -/
@[paper Lan26m "lem:sites-affine-equivalence" "(the functor)"]
theorem nonempty_derivedAssociated_iso :
    Nonempty (derivedAssociated U ≅
      (tilde.functor Γ((toScheme B S hS).obj U, ⊤)).mapDerivedCategory ⋙
        Scheme.Modules.derivedPullback ((toScheme B S hS).obj U).isoSpec.hom ⋙
          schemeAssociated U) := by
  let F := tilde.functor Γ((toScheme B S hS).obj U, ⊤)
  let G := Scheme.Modules.pullback ((toScheme B S hS).obj U).isoSpec.hom
  have : PreservesFiniteLimits G := pullback_preservesFiniteLimits_of_isOpenImmersion _
  have : PreservesFiniteColimits G := preservesFiniteColimits_modulesPullback _
  let K : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace U)) := associated U
  have : PreservesFiniteLimits K := preservesFiniteLimits_associated U
  have : PreservesFiniteColimits K := inferInstanceAs (PreservesFiniteColimits (associated U))
  have : K.Additive := Functor.additive_of_preserves_binary_products K
  exact ⟨mapDerivedCategoryIsoCompComp F G (schemeAssociatedModule U) K
    (Iso.refl _) ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (Scheme.Modules.derivedPullbackIsoMapDerivedCategory
        ((toScheme B S hS).obj U).isoSpec.hom).symm (schemeAssociated U))⟩

/-- **Lemma 2.6** (`lem:sites-affine`), (1), derived tensor products: there are isomorphisms
`Φ(M ⊗^L_A N) ≅ Φ(M) ⊗^L Φ(N)`, natural in `M, N ∈ D(A)`. This is AxiomMath's
`representedAffineDerivedTensorBifunctorIso` ([Stacks, Tag 08DX]).

Source statement: "Moreover, it is compatible with derived tensor products." -/
@[paper Lan26m "lem:sites-affine-equivalence" "(derived tensor products)"]
theorem nonempty_tensor_comp_derivedAssociated_iso :
    Nonempty ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
          Γ((toScheme B S hS).obj U, ⊤)).tensor ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedAssociated U) ≅
      derivedAssociated U ⋙ tensor (space U) ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedAssociated U)) :=
  ⟨(representedAffineDerivedTensorBifunctorIso B S hS U).symm⟩

/-! ### Cohomology -/

/-- For a complex `M` of `A`-modules, `Hom(A[0], M[i]) ≅ H^i(M)`. -/
private theorem nonempty_hom_single_self_shift_addEquiv {R : Type u} [CommRing R]
    (M : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    Nonempty (((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ M⟦i⟧) ≃+
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) := by
  have : Projective (ModuleCat.of R R) :=
    ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{1} _)
  let e := ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).shiftIso i 0 i (by lia)).app M
  exact ⟨(DerivedCategory.homologyFromSingleAddEquiv (ModuleCat.of R R) (M⟦i⟧) 0).trans
    (ModuleCat.homAddEquiv.trans ((LinearMap.ringLmapEquivSelf R R _).toAddEquiv.trans
      e.toLinearEquiv.toAddEquiv))⟩

/-- For `M ∈ D(A)` and `E ≅ Φ(M)`, there is an isomorphism from `H^i(X, E) = Hom(𝒪_X, E[i])` to
`H^i(M)`. -/
theorem nonempty_cohomology_addEquiv_homology
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E) (i : ℤ) :
    Nonempty ((structureObj (space U) ⟶ E⟦i⟧) ≃+
      (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M) := by
  let e₀ : (derivedAssociated U).obj ((DerivedCategory.singleFunctor _ 0).obj
      (ModuleCat.of Γ((toScheme B S hS).obj U, ⊤) Γ((toScheme B S hS).obj U, ⊤))) ≅
      structureObj (space U) := representedAffineDerivedAssociatedSingleUnitIso B S hS U 0
  let e₁ := ((derivedAssociated U).commShiftIso i).app M ≪≫ (shiftFunctor _ i).mapIso e
  obtain ⟨φ⟩ := nonempty_hom_single_self_shift_addEquiv M i
  have : (derivedAssociated U).Additive := inferInstance
  exact ⟨AddEquiv.trans (AddEquiv.symm (AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun f ↦ e₀.inv ≫ (derivedAssociated U).map f ≫ e₁.hom) fun f g ↦ by simp)
      ((Iso.homCongr e₀ e₁).bijective.comp
        ((fullyFaithfulDerivedAssociated U).map_bijective _ _)))) φ⟩

/-- **Lemma 2.6** (`lem:sites-affine`), (1), cohomology: let `E ∈ D_qc(X)` correspond to `M ∈ D(A)`.
Then `H^i(M) ≅ H^i(RΓ(X, E)) ≅ Γ(X, ℋ^i(E))` as `A`-modules, `H^i(X, E) = Hom(𝒪_X, E[i])` is
isomorphic to `H^i(M)`, and `ℋ^i(E) ≅ ε_X^*(H^i(M)^~)`.

Source statement: "If $E \in D_{\operatorname{qc}}(X)$ corresponds to $M \in D(A)$, then
$$H^i(M) \cong H^i(X, E) \cong \Gamma(X, \mathcal{H}^i(E))
\textrm{ and } \mathcal{H}^i(E) \cong \varepsilon_X^\ast\widetilde{H^i(M)}.$$" -/
@[paper Lan26m "lem:sites-affine-equivalence" "(cohomology)"]
theorem nonempty_homology_iso
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ i).obj M ≅
        (DerivedCategory.homologyFunctor _ i).obj ((derivedSections U).obj E)) ∧
      Nonempty ((structureObj (space U) ⟶ E⟦i⟧) ≃+
        (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj
          M) ∧
      Nonempty ((DerivedCategory.homologyFunctor _ i).obj ((derivedSections U).obj E) ≅
        (sections U).obj ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj E)) ∧
      Nonempty ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj E ≅
        (associated U).obj ((DerivedCategory.homologyFunctor _ i).obj M)) := by
  have hE : Dqc (space U) E := Dqc_of_iso e (dqc_derivedAssociated U M)
  have := (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).2.1 M
  exact ⟨⟨(DerivedCategory.homologyFunctor _ i).mapIso
      (asIso ((derivedAssociatedAdjunction U).unit.app M) ≪≫ (derivedSections U).mapIso e)⟩,
    nonempty_cohomology_addEquiv_homology U e i,
    ⟨representedAffineDerivedSectionsHomologyIso B S hS U E hE i⟩,
    ⟨(DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).mapIso e.symm ≪≫
        homologyIso U M i⟩⟩

/-- **Lemma 2.6** (`lem:sites-affine`), (1), vanishing: `H^i(X, F) = 0` for `i > 0` and every
quasi-coherent module `F` on `X`.

Source statement: "In particular, $H^i(X, \mathcal{F}) = 0$ for $i > 0$ and every quasi-coherent
$\mathcal{O}_X$-module $\mathcal{F}$." -/
@[paper Lan26m "lem:sites-affine-equivalence" "(vanishing)"]
theorem subsingleton_cohomology_of_pos (F : Space.Modules.{u, u} B S hS (space U).1 (space U).2)
    (hF : F.IsQuasicoherentOnSite) {i : ℤ} (hi : 0 < i) :
    Subsingleton (structureObj (space U) ⟶
      ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS (space U).1 (space U).2) 0).obj F)⟦i⟧) := by
  have hE : Dqc (space U) ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS (space U).1 (space U).2) 0).obj F) :=
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _
      (isWeakSerre_isQuasicoherentOnSite_of_isAlgebraicSpace B S hS (space U).1 (space U).2) 0 hF
  have := (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).2.2 _ hE
  let e := asIso ((derivedAssociatedAdjunction U).counit.app ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS (space U).1 (space U).2) 0).obj F))
  obtain ⟨-, ⟨φ⟩, ⟨e'⟩, -⟩ := nonempty_homology_iso U e i
  have hz := DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS (space U).1 (space U).2) 0).obj F) 0 i hi
  have h := ModuleCat.subsingleton_of_isZero (((sections U).map_isZero hz).of_iso e')
  exact @Function.Injective.subsingleton _ _ _ φ.injective h

/-! ### Coherent cohomology -/

section Coherent

/-- For an isomorphism `e : X ≅ Y` of locally Noetherian schemes, a module on `Y` is coherent if
and only if its pullback along `e` is. -/
private theorem isCoherent_pullback_iff {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (e : X ≅ Y) (F : Y.Modules) :
    ((Scheme.Modules.pullback e.hom).obj F).IsCoherent ↔ F.IsCoherent := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ isCoherent_pullback e.hom F⟩
  exact isCoherent_of_modulesIso ((Scheme.Modules.pullbackComp e.inv e.hom).app F ≪≫
    (Scheme.Modules.pullbackCongr e.inv_hom_id).app F ≪≫ (Scheme.Modules.pullbackId Y).app F)
    (isCoherent_pullback e.inv ((Scheme.Modules.pullback e.hom).obj F))

/-- For `A` Noetherian, the module `ε_X^*(N^~)` is coherent if and only if `N` is finitely
generated ([Stacks, Tag 01XZ]). -/
theorem coh_associated_iff [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)]
    (N : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) :
    coh (space U) ((associated U).obj N) ↔ Module.Finite Γ((toScheme B S hS).obj U, ⊤) N := by
  have : IsLocallyNoetherian ((toScheme B S hS).obj U) :=
    isLocallyNoetherian_of_isOpenImmersion ((toScheme B S hS).obj U).isoSpec.hom
  refine (isCoherent_iff_coh_schemeAssociatedModule U
    ((Scheme.Modules.pullback ((toScheme B S hS).obj U).isoSpec.hom).obj (tilde N))
    inferInstance).symm.trans ((isCoherent_pullback_iff _ _).trans ⟨fun h ↦ ?_, fun _ ↦
      tilde_isCoherent_of_finite N⟩)
  exact (tilde_isFiniteType_iff N).1
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).2

/-- **Lemma 2.6** (`lem:sites-affine`), (2): for `A` Noetherian, the equivalence `D(A) ≌ D_qc(X)`
restricts to equivalences from `D^b_coh(A)`, the bounded complexes with finitely generated
cohomology modules, to `D^b_coh(X)`, and from the pseudocoherent complexes to `D^-_coh(X)`.

Source statement: "If $A$ is Noetherian, then under this equivalence
$D^b_{\operatorname{coh}}(X)$ corresponds to $D^b_{\operatorname{coh}}(A)$, and
$D^-_{\operatorname{coh}}(X)$ to the pseudocoherent complexes." -/
@[paper Lan26m "lem:sites-affine-coherent"]
theorem isEquivalenceOn_boundedCoh_and_dminusCoh
    [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)] :
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBBounded
        fun N : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) ↦
          Module.Finite Γ((toScheme B S hS).obj U, ⊤) N)
      (DerivedCategoryB.derivedCategoryBBounded (coh (space U))) (derivedAssociated U) ∧
    IsEquivalenceOn (fun M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ↦
        StacksDraft.PseudoCoherence.IsPseudoCoherent M)
      (DminusCoh (space U)) (derivedAssociated U) := by
  have := (DirectImageLocalization.isWeakSerre_coh (space U)).isClosedUnderIsomorphisms
  have hzero (M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) (n : ℤ) :
      IsZero ((DerivedCategory.homologyFunctor _ n).obj M) ↔
        IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (space U).1
          (space U).2) n).obj ((derivedAssociated U).obj M)) :=
    ((homologyIso U M n).isZero_iff.trans
      (isZero_obj_iff_of_bijective_map
        ((representedAffineAssociatedFullyFaithful B S hS U).map_bijective _ _))).symm
  have hcoh (M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) (n : ℤ) :
      Module.Finite Γ((toScheme B S hS).obj U, ⊤) ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) n).obj M) ↔
        coh (space U) ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (space U).1
          (space U).2) n).obj ((derivedAssociated U).obj M)) :=
    (((coh (space U)).prop_iff_of_iso (homologyIso U M n)).trans (coh_associated_iff U _)).symm
  have h := (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).1
  have : (DerivedCategoryB.derivedCategoryBBounded (coh (space U))).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (DirectImageLocalization.isWeakSerre_coh _)
  have : (DminusCoh (space U)).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBMinus_isClosedUnderIsomorphisms _
      (DirectImageLocalization.isWeakSerre_coh _)
  refine ⟨isEquivalenceOn_of_le h le_top (fun E hE n ↦ (hE.2 n).1) fun M _ ↦ ?_,
    isEquivalenceOn_of_le h le_top (fun E hE n ↦ (hE.2 n).1) fun M _ ↦ ?_⟩
  · exact and_congr (and_congr
      (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ hzero M n)
      (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ hzero M n)) (forall_congr' (hcoh M))
  · exact (StacksDraft.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology M 0
      Γ((toScheme B S hS).obj U, ⊤)).2.1.trans (and_congr
        (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ hzero M n) (forall_congr' (hcoh M)))

end Coherent

end FourierMukai.AlgebraicSpace.Affine
