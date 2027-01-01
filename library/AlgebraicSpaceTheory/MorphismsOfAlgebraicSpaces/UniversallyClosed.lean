/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/UniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.PointsRelocalized
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.SelfProduct
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.Tactic.Basify
public import SchemeTheory.EtaleMorphismsOfSchemes.UniversallyInjectiveUnramified.ClosedImmersion

/-!
# Universally closed morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.universallyClosed_tfae`: **Stacks 03IT**, universal closedness is tested
  on base changes to affine schemes, and is local on the target.
* `AlgebraicGeometry.Space.isQuasiCompact_of_universallyClosed`: a universally closed morphism is
  quasi-compact ([Stacks, Tag 04XW]).
* `AlgebraicGeometry.Space.isSeparated_of_isSurjective_of_universallyClosed`: if `f` is surjective
  and universally closed and `f ≫ g` is separated, then `g` is separated ([Stacks, Tag 05Z2], (4)).
* `AlgebraicGeometry.Space.isSurjective_relocalize`,
  `AlgebraicGeometry.Space.isClosedMorphism_relocalize`,
  `AlgebraicGeometry.Space.universallyClosed_relocalize`: change of the base scheme.

## References

* [Stacks Project, Tag 03IT](https://stacks.math.columbia.edu/tag/03IT)
* [Stacks Project, Tag 04XW](https://stacks.math.columbia.edu/tag/04XW)
* [Stacks Project, Tag 05Z2](https://stacks.math.columbia.edu/tag/05Z2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `e ≫ g = s ≫ φ` be a morphism `D ⟶ Y` which factors through `Z` and through `V`. The base
change of `f : X ⟶ Y` to `D` is closed when formed by way of `Z` if it is closed when formed by way
of `V`. -/
private theorem isClosedMorphism_pullback_fst_of_comm
    {Z V D : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y) (φ : V ⟶ Y)
    (e : D ⟶ Z) (s : D ⟶ V) (hcomm : e ≫ g = s ≫ φ)
    (h : IsClosedMorphism B S hS (pullback.fst s (pullback.fst φ f))) :
    IsClosedMorphism B S hS (pullback.fst e (pullback.fst g f)) := by
  have hR : IsPullback (pullback.snd s (pullback.fst φ f) ≫ pullback.snd φ f)
      (pullback.fst s (pullback.fst φ f)) f (s ≫ φ) :=
    (IsPullback.of_hasPullback s (pullback.fst φ f)).flip.paste_horiz
      (IsPullback.of_hasPullback φ f).flip
  have hQ : IsPullback (pullback.snd e (pullback.fst g f) ≫ pullback.snd g f)
      (pullback.fst e (pullback.fst g f)) f (s ≫ φ) := by
    rw [← hcomm]
    exact (IsPullback.of_hasPullback e (pullback.fst g f)).flip.paste_horiz
      (IsPullback.of_hasPullback g f).flip
  exact isClosedMap_pointsMap_of_comp_isIso B S hS (hR.isoIsPullback _ _ hQ).inv
    (hR.isoIsPullback_inv_snd _ _ hQ) h

/-- The base change `Z ×_Y X ⟶ Z` is closed if its base changes along morphisms `D i ⟶ Z` are
closed, where the `D i ⟶ Z` are open on points and jointly surjective. -/
private theorem isClosedMorphism_pullback_fst_of_isOpenMap_cover
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {I : Type*} {D : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y)
    (a : ∀ i, D i ⟶ Z) (ha : ∀ i, IsOpenMap (pointsMap B S hS (D i) (a i)))
    (hcover : ∀ z, ∃ i w, pointsMap B S hS (D i) (a i) w = z)
    (hr : ∀ i, IsClosedMap (pointsMap B S hS (pullback (a i) (pullback.fst g f))
      (pullback.fst (a i) (pullback.fst g f)))) :
    IsClosedMorphism B S hS (pullback.fst g f) :=
  isClosedMap_of_isOpenMap_family_cartesian
    (pointsMap B S hS (pullback g f) (pullback.fst g f))
    (fun i ↦ pointsMap B S hS (pullback (a i) (pullback.fst g f))
      (pullback.snd (a i) (pullback.fst g f)))
    (fun i ↦ pointsMap B S hS (pullback (a i) (pullback.fst g f))
      (pullback.fst (a i) (pullback.fst g f)))
    (fun i ↦ pointsMap B S hS (D i) (a i))
    (fun _ d ↦ pointsMap_apply_comm B S hS pullback.condition.symm d)
    (fun i c w hcw ↦ exists_points_of_isPullback B S hS
      (IsPullback.of_hasPullback (a i) (pullback.fst g f)).flip c w hcw)
    (fun _ ↦ continuous_pointsMap B S hS _) ha hcover hr

/-- **Stacks 03IT, (2) ⟹ (1).** A morphism is universally closed if its base change along every
morphism from a scheme is closed. -/
theorem universallyClosed_of_isClosedMorphism_yoneda (f : X ⟶ Y)
    (h : ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
      IsClosedMorphism B S hS (pullback.fst g f)) :
    UniversallyClosed B S hS f := by
  intro Z hZ g
  obtain ⟨U, a, hasurj, haetale⟩ := hZ.exists_atlas
  refine isClosedMorphism_pullback_fst_of_isOpenMap_cover B S hS f g (I := PUnit.{1})
    (fun _ ↦ a) (fun _ ↦ AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a
      haetale)
    (fun z ↦ ?_) (fun _ ↦ isClosedMap_pointsMap_pullback_fst_pullback_fst B S hS f g a
      (h U (a ≫ g)))
  obtain ⟨w, hw⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS Z hZ U a).mp hasurj z
  exact ⟨⟨⟩, w, hw⟩

/-- Every point of the presheaf represented by `T` comes from an affine open subscheme of `T`. -/
private theorem exists_affineOpen_pointsMap_yonedaMap_eq (T : BigFppfOver B S hS)
    (z : points B S hS (yoneda.obj T)) :
    ∃ W : ((BigFppfOver.toScheme B S hS).obj T).affineOpens,
      ∃ w, pointsMap B S hS (yoneda.obj (openSiteObject B S hS T W.1))
        (yoneda.map (openSiteObjectHom B S hS T W.1)) w = z := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, -⟩ :=
    ((BigFppfOver.toScheme B S hS).obj T).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pointsToScheme B S hS T z)) isOpen_univ
  refine ⟨⟨W, hW⟩, exists_pointsMap_yonedaMap_eq_of_mem_range B S hS
    (openSiteObjectHom B S hS T W) z ?_⟩
  rw [map_openSiteObjectHom]
  exact ⟨⟨_, hzW⟩, rfl⟩

/-- **Stacks 03IT, (3) ⟹ (2).** If the base change of a morphism along every morphism from an affine
scheme is closed, then its base change along every morphism from a scheme is closed. -/
theorem isClosedMorphism_pullback_fst_of_affine (f : X ⟶ Y)
    (h : ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
        IsClosedMorphism B S hS (pullback.fst g f))
    (T : BigFppfOver B S hS) (φ : yoneda.obj T ⟶ Y) :
    IsClosedMorphism B S hS (pullback.fst φ f) := by
  refine isClosedMorphism_pullback_fst_of_isOpenMap_cover B S hS f φ
    (fun W : ((BigFppfOver.toScheme B S hS).obj T).affineOpens ↦
      yoneda.map (openSiteObjectHom B S hS T W.1))
    (fun W ↦ AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS
      (yoneda.map (openSiteObjectHom B S hS T W.1))
      ((presheaf_yoneda_map_etale_iff B S hS _).2 (inferInstanceAs (Etale W.1.ι))))
    (fun z ↦ exists_affineOpen_pointsMap_yonedaMap_eq B S hS T z)
    (fun W ↦ isClosedMap_pointsMap_pullback_fst_pullback_fst B S hS f φ
      (yoneda.map (openSiteObjectHom B S hS T W.1))
      (h (openSiteObject B S hS T W.1)
        (yoneda.map (openSiteObjectHom B S hS T W.1) ≫ φ) W.2))

/-- Let `φ i : V i ⟶ Y` be étale morphisms which are jointly surjective on points. If the base
change of `f : X ⟶ Y` along each `φ i` is universally closed, then `f` is universally closed. -/
private theorem universallyClosed_of_isEtale_cover (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    {I : Type*} {V : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hV : ∀ i, IsAlgebraicSpace B S hS (V i)) (φ : ∀ i, V i ⟶ Y)
    (hφ : ∀ i, IsEtale B S hS (φ i))
    (hcover : ∀ y, ∃ i v, pointsMap B S hS (V i) (φ i) v = y)
    (h : ∀ i, UniversallyClosed B S hS (pullback.fst (φ i) f)) :
    UniversallyClosed B S hS f := by
  intro Z hZ g
  have hD (i : I) : IsAlgebraicSpace B S hS (pullback g (φ i)) :=
    isAlgebraicSpace_pullback B S hS g (φ i) hZ (hV i) hY
  have hetale (i : I) : IsEtale B S hS (pullback.fst g (φ i)) :=
    isEtale_of_isPullback B S hS _ _ _ _ (AlgebraicSpaces.isPullback_fiberProduct B S hS
      (F := ⟨Z, hZ⟩) (G := ⟨V i, hV i⟩) (H := ⟨Y, hY⟩) (ObjectProperty.homMk g)
      (ObjectProperty.homMk (φ i))).flip (hφ i)
  refine isClosedMorphism_pullback_fst_of_isOpenMap_cover B S hS f g
    (fun i ↦ pullback.fst g (φ i))
    (fun i ↦ isOpenMap_pointsMap_of_isEtale B S hS _ (hD i) hZ (hetale i)) (fun z ↦ ?_)
    (fun i ↦ isClosedMorphism_pullback_fst_of_comm B S hS f g (φ i) _ (pullback.snd g (φ i))
      pullback.condition (h i _ (hD i) (pullback.snd g (φ i))))
  obtain ⟨i, v, hv⟩ := hcover (pointsMap B S hS Z g z)
  obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS
    (IsPullback.of_hasPullback g (φ i)) z v hv.symm
  exact ⟨i, w, hw⟩

/-- **Stacks 03IT, (4) ⟹ (1).** A morphism is universally closed if its base change along some
surjective étale morphism from a scheme is universally closed. -/
theorem universallyClosed_of_etale_atlas (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (V : BigFppfOver B S hS) (φ : yoneda.obj V ⟶ Y)
    (hφsurj : IsSurjective B S hS φ) (hφetale : IsEtale B S hS φ)
    (h : UniversallyClosed B S hS (pullback.fst φ f)) :
    UniversallyClosed B S hS f :=
  universallyClosed_of_isEtale_cover B S hS hY f (I := PUnit.{1})
    (fun _ ↦ isAlgebraicSpace_yoneda B S hS V) (fun _ ↦ φ) (fun _ ↦ hφetale)
    (fun y ↦ ⟨⟨⟩, hφsurj y⟩) fun _ ↦ h

/-- **Stacks 03IT, (5) ⟹ (1).** A morphism is universally closed if its base changes along the
members of some Zariski covering of the target are universally closed. -/
private theorem universallyClosed_of_isZariskiCover (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    {I : Type u} (U : I → Subfunctor Y) (hU : IsZariskiCover B S hS I U)
    (h : ∀ i, UniversallyClosed B S hS (pullback.fst (U i).ι f)) :
    UniversallyClosed B S hS f :=
  universallyClosed_of_isEtale_cover B S hS hY f (fun i ↦ (hU.1 i).1) (fun i ↦ (U i).ι)
    (fun i ↦ isEtale_of_presheaf_etale B S hS
      (presheaf_etale_of_isOpenImmersion B S hS (hU.1 i).2))
    (fun y ↦ Set.mem_iUnion.1
      ((isZariskiCover_iff_iUnion_points B S hS Y hY I U hU.1).1 hU ▸ Set.mem_univ y)) h

/-- **Stacks 03IT.** Equivalent conditions on a morphism `f : X ⟶ Y` of algebraic spaces: it is
universally closed; its base change along every morphism from a scheme is closed; the same for
affine schemes; its base change along some surjective étale morphism from a scheme is universally
closed; its base changes along the members of some Zariski covering of `Y` are universally closed.
-/
@[stacks 03IT]
theorem universallyClosed_tfae (_hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    List.TFAE
      [UniversallyClosed B S hS f,
        ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
          IsClosedMorphism B S hS (pullback.fst g f),
        ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
          IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
            IsClosedMorphism B S hS (pullback.fst g f),
        ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
          IsSurjective B S hS g ∧ IsEtale B S hS g ∧
            UniversallyClosed B S hS (pullback.fst g f),
        ∃ (I : Type u) (U : I → Subfunctor Y) (_ : IsZariskiCover B S hS I U),
          ∀ i, UniversallyClosed B S hS (pullback.fst (U i).ι f)] := by
  tfae_have 1 → 2 := fun h Z g ↦ h (yoneda.obj Z) (isAlgebraicSpace_yoneda B S hS Z) g
  tfae_have 2 → 3 := fun h Z g _ ↦ h Z g
  tfae_have 3 → 1 := fun h ↦ universallyClosed_of_isClosedMorphism_yoneda B S hS f
    (isClosedMorphism_pullback_fst_of_affine B S hS f h)
  tfae_have 1 → 4 := fun h ↦ by
    obtain ⟨U, a, hasurj, haetale⟩ := hY.exists_atlas
    exact ⟨U, a, (presheafSurjective_iff_isSurjective_yoneda B S hS Y hY U a).mp hasurj,
      isEtale_of_presheaf_etale B S hS haetale,
      universallyClosed_pullback B S hS f a h⟩
  tfae_have 4 → 1 := fun h ↦ by
    obtain ⟨V, a, hasurj, haetale, hbase⟩ := h
    exact universallyClosed_of_etale_atlas B S hS hY f V a hasurj haetale hbase
  tfae_have 1 → 5 := fun h ↦ ⟨PUnit, fun _ ↦ ⊤, isZariskiCover_top hY, fun _ ↦
    universallyClosed_pullback B S hS f _ h⟩
  tfae_have 5 → 1 := fun h ↦ by
    obtain ⟨I, U, hU, hlocal⟩ := h
    exact universallyClosed_of_isZariskiCover B S hS hY f U hU hlocal
  tfae_finish

/-- Let `Z` be a closed set of prime ideals of a polynomial ring and `t` a prime ideal which is not
in `Z`. Then there is a prime ideal outside `Z` which contains all but finitely many variables. -/
private theorem exists_notMem_forall_X_mem {K ι : Type*} [CommRing K]
    {Z : Set (PrimeSpectrum (MvPolynomial ι K))} (hZ : IsClosed Z)
    {t : PrimeSpectrum (MvPolynomial ι K)} (ht : t ∉ Z) :
    ∃ (σ : Finset ι) (t' : PrimeSpectrum (MvPolynomial ι K)), t' ∉ Z ∧
      ∀ i ∉ σ, MvPolynomial.X i ∈ t'.asIdeal := by
  classical
  obtain ⟨_, ⟨g, rfl⟩, htg, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open ht hZ.isOpen_compl
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval fun i ↦ if i ∈ g.vars then MvPolynomial.X i else 0
  have hφ : φ g = g := MvPolynomial.aeval_ite_mem_eq_self g subset_rfl
  refine ⟨g.vars, PrimeSpectrum.comap φ.toRingHom t, hg ?_, fun i hi ↦ ?_⟩
  · change φ g ∉ t.asIdeal
    rw [hφ]
    exact htg
  · change φ (MvPolynomial.X i) ∈ t.asIdeal
    simp [φ, hi]

/-- Let `P` be covered by quasi-compact open subsets `C i`, and let `T` be the affine space over a
field with one coordinate for each `i`. Let `Q` map to `P` and to `T` such that every pair of points
is the image of a point of `Q`. If `Q ⟶ T` is closed, then `P` is quasi-compact. -/
private theorem compactSpace_of_isClosedMap_primeSpectrum_mvPolynomial {K ι : Type*} [Field K]
    {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] (π : Q → P)
    (τ : Q → PrimeSpectrum (MvPolynomial ι K)) (hπ : Continuous π) (hτ : Continuous τ)
    (hclosed : IsClosedMap τ) (hsurj : ∀ x t, ∃ w, π w = x ∧ τ w = t)
    (C : ι → Set P) (hCopen : ∀ i, IsOpen (C i)) (hCcompact : ∀ i, IsCompact (C i))
    (hCcover : ∀ x, ∃ i, x ∈ C i) :
    CompactSpace P := by
  let D (i : ι) := PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial ι K)
  let W : Set Q := (⋃ i, π ⁻¹' C i ∩ τ ⁻¹' D i)ᶜ
  have hW : IsClosed W := (isOpen_iUnion fun i ↦
    ((hCopen i).preimage hπ).inter ((D i).2.preimage hτ)).isClosed_compl
  let ψ : MvPolynomial ι K →ₐ[K] K := MvPolynomial.aeval fun _ ↦ 1
  let t : PrimeSpectrum (MvPolynomial ι K) := PrimeSpectrum.comap ψ.toRingHom ⊥
  have ht (i : ι) : t ∈ D i := by
    change ψ (MvPolynomial.X i) ∉ (⊥ : Ideal K)
    simp [ψ]
  have htW : t ∉ τ '' W := by
    rintro ⟨w, hw, hwt⟩
    obtain ⟨i, hi⟩ := hCcover (π w)
    exact hw (Set.mem_iUnion.2 ⟨i, hi, (hwt.symm ▸ ht i : τ w ∈ D i)⟩)
  obtain ⟨σ, t', ht', hσ⟩ := exists_notMem_forall_X_mem (hclosed _ hW) htW
  suffices hcov : ⋃ i ∈ σ, C i = Set.univ from
    ⟨hcov ▸ σ.isCompact_biUnion fun i _ ↦ hCcompact i⟩
  refine Set.iUnion₂_eq_univ_iff.2 fun x ↦ ?_
  by_contra hx
  push Not at hx
  obtain ⟨w, rfl, rfl⟩ := hsurj x t'
  refine ht' ⟨w, fun hw ↦ ?_, rfl⟩
  obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion.1 hw
  exact hi' (hσ i fun h ↦ hx i h hi)

/-- The point space of an algebraic space is covered by quasi-compact open subsets, indexed by the
affine open subschemes of a scheme of the site. -/
private theorem exists_isOpen_isCompact_cover_points
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F) :
    ∃ (U : BigFppfOver B S hS)
      (C : ((BigFppfOver.toScheme B S hS).obj U).directedAffineCover.I₀ →
        Set (points B S hS F)),
      (∀ i, IsOpen (C i)) ∧ (∀ i, IsCompact (C i)) ∧ ∀ x, ∃ i, x ∈ C i := by
  obtain ⟨U, a, hs, ha⟩ := hF.exists_atlas
  let c (W : ((BigFppfOver.toScheme B S hS).obj U).affineOpens) :=
    yoneda.map (openSiteObjectHom B S hS U W.1) ≫ a
  refine ⟨U, fun W ↦ Set.range (pointsMap B S hS _ (c W)), fun W ↦ ?_, fun W ↦ ?_, fun x ↦ ?_⟩
  · exact (AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS _
      (presheaf_etale_openSiteObjectHom_comp B S hS U W.1 a ha)).isOpen_range
  · have : IsAffine ((BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS U W.1)) := W.2
    have := compactSpace_points_yoneda B S hS (openSiteObject B S hS U W.1)
    exact isCompact_range (continuous_pointsMap B S hS _)
  · obtain ⟨y, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).1 hs x
    obtain ⟨W, w, rfl⟩ := exists_affineOpen_pointsMap_yonedaMap_eq B S hS U y
    exact ⟨W, w, pointsMap_comp_apply B S hS _ _ _⟩

/-- An algebraic space which is universally closed over the spectrum of a field has quasi-compact
point space. -/
private theorem compactSpace_points_of_universallyClosed_specField {K : Type u} [Field K]
    (hK : B.Contains (Spec (.of K))) (b : Spec (.of K) ⟶ S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (f : F ⟶ yoneda.obj (Over.mk (⟨b⟩ : B.obj hK ⟶ B.obj hS) : BigFppfOver B S hS))
    (hf : UniversallyClosed B S hS f) :
    CompactSpace (points B S hS F) := by
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj
      (Over.mk (⟨b⟩ : B.obj hK ⟶ B.obj hS) : BigFppfOver B S hS)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have := (schemePointsHomeomorph B S hS
    (Over.mk (⟨b⟩ : B.obj hK ⟶ B.obj hS))).injective.subsingleton
  obtain ⟨U, C, hCopen, hCcompact, hCcover⟩ := exists_isOpen_isCompact_cover_points B S hS hF
  let I := ((BigFppfOver.toScheme B S hS).obj U).directedAffineCover.I₀
  let c : B.obj (affineCoverPolynomial_size_lt B U.left.property K hK) ⟶ B.obj hK :=
    ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial I K))⟩
  let T : BigFppfOver B S hS := Over.mk (c ≫ (⟨b⟩ : B.obj hK ⟶ B.obj hS))
  let q : T ⟶ Over.mk (⟨b⟩ : B.obj hK ⟶ B.obj hS) := Over.homMk c
  let e : points B S hS (yoneda.obj T) ≃ₜ PrimeSpectrum (MvPolynomial I K) :=
    schemePointsHomeomorph B S hS T
  refine compactSpace_of_isClosedMap_primeSpectrum_mvPolynomial
    (pointsMap B S hS _ (pullback.snd (yoneda.map q) f))
    (e ∘ pointsMap B S hS _ (pullback.fst (yoneda.map q) f)) (continuous_pointsMap B S hS _)
    (e.continuous.comp (continuous_pointsMap B S hS _))
    (e.isClosedMap.comp (hf _ (isAlgebraicSpace_yoneda B S hS T) (yoneda.map q)))
    (fun x t ↦ ?_) C hCopen hCcompact hCcover
  obtain ⟨w, hw₁, hw₂⟩ := exists_points_of_isPullback B S hS
    (IsPullback.of_hasPullback (yoneda.map q) f) (e.symm t) x (Subsingleton.elim _ _)
  exact ⟨w, hw₂, by rw [Function.comp_apply, hw₁, e.apply_symm_apply]⟩

/-- The fibres of a universally closed morphism on points are quasi-compact. -/
private theorem isCompact_preimage_singleton_of_universallyClosed
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : UniversallyClosed B S hS f)
    (y : points B S hS G) : IsCompact (pointsMap B S hS F f ⁻¹' {y}) := by
  obtain ⟨q, rfl⟩ := Quot.exists_rep y
  let α := fieldMorphism B S hS G q
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj q.siteObject) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum q.carrier))
  have := (schemePointsHomeomorph B S hS q.siteObject).injective.subsingleton
  have hα (z : points B S hS (yoneda.obj q.siteObject)) :
      pointsMap B S hS _ α z = Quot.mk _ q := by
    rw [Subsingleton.elim z ((q.tautological B S hS).class B S hS _)]
    exact AlgebraicGeometry.Space.FieldValuedPoint.pointsMap_class_tautological B S hS q
  have : CompactSpace (points B S hS (pullback α f)) :=
    compactSpace_points_of_universallyClosed_specField B S hS q.contained q.toBase
      (isAlgebraicSpace_pullback B S hS α f (isAlgebraicSpace_yoneda B S hS _) hF hG)
      (pullback.fst α f) (universallyClosed_pullback B S hS f α hf)
  convert isCompact_range (continuous_pointsMap B S hS (pullback.snd α f))
  ext x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS (IsPullback.of_hasPullback α f)
      ((q.tautological B S hS).class B S hS _) x ((hα _).trans hx.symm)
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    exact (pointsMap_apply_comm B S hS pullback.condition w).symm.trans (hα _)

/-- If the target of a universally closed morphism has quasi-compact point space, then so has its
source. -/
private theorem compactSpace_points_of_universallyClosed
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : UniversallyClosed B S hS f)
    [CompactSpace (points B S hS G)] :
    CompactSpace (points B S hS F) := by
  have hproper : IsProperMap (pointsMap B S hS F f) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_pointsMap B S hS f,
      isClosed_of_universallyClosed B S hS hG f hf,
      isCompact_preimage_singleton_of_universallyClosed B S hS hF hG f hf⟩
  exact ⟨by simpa using hproper.isCompact_preimage isCompact_univ⟩

/-- **Stacks 04XW.** A universally closed morphism is quasi-compact. -/
@[stacks 04XW]
theorem isQuasiCompact_of_universallyClosed
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : UniversallyClosed B S hS f) :
    IsQuasiCompact B S hS f := by
  refine ((isQuasiCompact_tfae B S hS hF hG f).out 3 1).mp fun Z g hZ ↦ ?_
  have := hZ
  have hbase : IsAlgebraicSpace B S hS (pullback g f) :=
    isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS Z) hF hG
  have := compactSpace_points_yoneda B S hS Z
  rw [isQuasiCompactSpace_iff_compactSpace_points B S hS _ hbase]
  exact compactSpace_points_of_universallyClosed B S hS hbase
    (isAlgebraicSpace_yoneda B S hS Z) (pullback.fst g f)
    (universallyClosed_pullback B S hS f g hf)

/-- If the relative diagonal of a morphism is universally closed, then the morphism is
separated. -/
private theorem isSeparated_of_universallyClosed_diagonal {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (g : Y ⟶ T)
    (h : UniversallyClosed B S hS (pullback.diagonal g)) : IsSeparated B S hS g := by
  have hrep := relativelyRepresentable_pullbackDiagonal B S hS g hY
  have hpres := presheaf_universallyClosed_of_universallyClosed B S hS hrep h
  have hlft := presheaf_locallyOfFiniteType_pullbackDiagonal B S hS g hY
  have hmono := presheaf_monomorphisms_pullbackDiagonal B S hS g hY
  refine ⟨hrep, fun _ _ k fst snd sq ↦ ?_⟩
  have h := (closedImmersion_conditions_tfae ((BigFppfOver.toScheme B S hS).map snd)).out 5 1
  exact (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono _).2
    (h.1 ⟨hpres.2 k fst snd sq, hlft.2 k fst snd sq, hmono.2 k fst snd sq⟩)

/-- **Stacks 05Z2, (4).** Let `X ⟶ Y` be surjective and universally closed. If `X` is separated over
`T`, then `Y` is separated over `T`. -/
@[stacks 05Z2 "part (4): separated over the base"]
theorem isSeparated_of_isSurjective_of_universallyClosed
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hT : IsAlgebraicSpace B S hS T) (f : X ⟶ Y) (g : Y ⟶ T)
    (hfsurj : IsSurjective B S hS f) (hfclosed : UniversallyClosed B S hS f)
    (hsep : IsSeparated B S hS (f ≫ g)) :
    IsSeparated B S hS g := by
  have hXX : IsAlgebraicSpace B S hS (pullback (f ≫ g) (f ≫ g)) :=
    isAlgebraicSpace_pullback B S hS (f ≫ g) (f ≫ g) hX hX hT
  have hYY : IsAlgebraicSpace B S hS (pullback g g) :=
    isAlgebraicSpace_pullback B S hS g g hY hY hT
  have hm : UniversallyClosed B S hS
      (pullback.map (f ≫ g) (f ≫ g) g g f f (𝟙 T) (by simp) (by simp)) :=
    universallyClosed_selfProductMap (Bs := (⟨T, hT⟩ : AlgebraicSpaces B S hS))
      (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (ObjectProperty.homMk g) (ObjectProperty.homMk f) hfclosed
  have hcomp : UniversallyClosed B S hS (f ≫ pullback.diagonal g) := by
    rw [pullback.comp_diagonal]
    exact universallyClosed_comp B S hS hXX hYY _ _
      (universallyClosed_of_isClosedImmersion B S hS hX hXX _ hsep) hm
  exact isSeparated_of_universallyClosed_diagonal B S hS hY g
    (universallyClosed_of_isSurjective_comp B S hS f (pullback.diagonal g) hcomp hfsurj)

/-! ### Change of the base scheme -/

section Relocalize

variable (S' : Scheme.{u}) (hS' : B.Contains S') (k : B.obj hS ⟶ B.obj hS')

/-- The image of a surjective morphism under a change of the base scheme `S ⟶ S'` is surjective. -/
theorem isSurjective_relocalize (f : X ⟶ Y) (hf : IsSurjective B S hS f) :
    IsSurjective B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) := by
  intro y
  obtain ⟨y₀, rfl⟩ := relocalizedPointsMap_surjective B S S' hS hS' k Y y
  obtain ⟨x, rfl⟩ := hf y₀
  exact ⟨relocalizedPointsMap B S S' hS hS' k X x,
    (relocalizedPointsMap_naturality B S S' hS hS' k f x).symm⟩

/-- The point topology of an algebraic space over `S` is induced by the point topology of its image
under a change of the base scheme `S ⟶ S'`. -/
theorem pointTopology_eq_induced_relocalizedPointsMap
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    pointTopology B S hS F =
      TopologicalSpace.induced (relocalizedPointsMap B S S' hS hS' k F)
        (pointTopology B S' hS' ((OverShriek.relocalizePresheafFunctor k).obj F)) :=
  congrArg (fun T : PointTopologyFamily B S hS ↦ T.topology F hF)
    (PointTopologyFamily.eq B S hS (pointTopologyFamily B S hS)
      (relocalizedPointTopologyFamily B S S' hS hS' k))

/-- Let the surjections `u : A → A'` and `v : C → C'` induce the topologies of `A` and `C`, and let
`q ∘ u = v ∘ p`. If `p` is closed, then `q` is closed. -/
private theorem isClosedMap_of_topology_eq_induced {A C A' C' : Type*}
    [tA : TopologicalSpace A] [tC : TopologicalSpace C] [tA' : TopologicalSpace A']
    [tC' : TopologicalSpace C'] (u : A → A') (v : C → C') (hu : Function.Surjective u)
    (hv : Function.Surjective v) (htA : tA = TopologicalSpace.induced u tA')
    (htC : tC = TopologicalSpace.induced v tC') (p : A → C) (q : A' → C')
    (hcomm : ∀ a, q (u a) = v (p a)) (hp : IsClosedMap p) : IsClosedMap q := by
  subst htA
  subst htC
  intro D hD
  obtain ⟨E, hE, hEeq⟩ := isClosed_induced_iff.1 (hp _ (isClosed_induced_iff.2 ⟨D, hD, rfl⟩))
  have himg : q '' D = E :=
    calc q '' D = q '' (u '' (u ⁻¹' D)) := by rw [Set.image_preimage_eq _ hu]
      _ = v '' (p '' (u ⁻¹' D)) := by
          rw [← Set.image_comp, ← Set.image_comp]
          exact Set.image_congr' hcomm
      _ = v '' (v ⁻¹' E) := by rw [hEeq]
      _ = E := Set.image_preimage_eq _ hv
  rw [himg]
  exact hE

/-- The image of a closed morphism under a change of the base scheme `S ⟶ S'` is closed. -/
theorem isClosedMorphism_relocalize (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsClosedMorphism B S hS f) :
    IsClosedMorphism B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) :=
  isClosedMap_of_topology_eq_induced (relocalizedPointsMap B S S' hS hS' k X)
    (relocalizedPointsMap B S S' hS hS' k Y)
    (relocalizedPointsMap_surjective B S S' hS hS' k X)
    (relocalizedPointsMap_surjective B S S' hS hS' k Y)
    (pointTopology_eq_induced_relocalizedPointsMap B S hS S' hS' k X hX)
    (pointTopology_eq_induced_relocalizedPointsMap B S hS S' hS' k Y hY)
    _ _ (fun x ↦ (relocalizedPointsMap_naturality B S S' hS hS' k f x).symm) hf

/-- The image of a universally closed morphism under a change of the base scheme `S ⟶ S'` is
universally closed. -/
theorem universallyClosed_relocalize (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : UniversallyClosed B S hS f) :
    UniversallyClosed B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) := by
  set Λ := OverShriek.relocalizePresheafFunctor k with hΛdef
  refine universallyClosed_of_isClosedMorphism_yoneda B S' hS' (Λ.map f) ?_
  intro W a
  obtain ⟨U, e, b, rfl⟩ := exists_relocalized_yoneda_factorization B S S' hS hS' k Y W a
  have hUalg := isAlgebraicSpace_yoneda B S hS U
  have hPalg : IsAlgebraicSpace B S hS (pullback b f) :=
    isAlgebraicSpace_pullback B S hS b f hUalg hX hY
  have hclosed : IsClosedMorphism B S' hS' (Λ.map (pullback.fst b f)) :=
    isClosedMorphism_relocalize B S hS S' hS' k hPalg hUalg _ (hf _ hUalg b)
  set iU := relocalizedYonedaIso B (B.obj hS) (B.obj hS') k U with hiUdef
  have hpb : IsPullback (Λ.map (pullback.fst b f) ≫ iU.hom ≫ yoneda.map e.inv)
      (Λ.map (pullback.snd b f))
      (yoneda.map e.hom ≫ iU.inv ≫ Λ.map b) (Λ.map f) :=
    ((IsPullback.of_hasPullback b f).map Λ).of_iso (Iso.refl _)
      (iU ≪≫ (yoneda.mapIso e).symm) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  have hgoal : IsClosedMorphism B S' hS'
      (Λ.map (pullback.fst b f) ≫ iU.hom ≫ yoneda.map e.inv) := by
    change IsClosedMap (pointsMap B S' hS' _ (Λ.map (pullback.fst b f) ≫ _))
    rw [pointsMap_comp]
    exact (isClosedMap_pointsMap_of_isIso B S' hS' (iU.hom ≫ yoneda.map e.inv)).comp hclosed
  exact isClosedMap_pointsMap_of_comp_isIso B S' hS' hpb.isoPullback.inv
    hpb.isoPullback_inv_fst hgoal

end Relocalize

/-- The terminal presheaf on the big fppf site of `T` is an algebraic space over `T`. -/
theorem isAlgebraicSpace_terminal (T : Scheme.{u}) (hT : B.Contains T) :
    IsAlgebraicSpace B T hT (⊤_ ((BigFppfOver B T hT)ᵒᵖ ⥤ Type u)) := by
  have hV : IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hT)))) :=
    (Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _
  exact isAlgebraicSpace_of_iso B T hT (hV.uniqueUpToIso terminalIsTerminal)
    (isAlgebraicSpace_yoneda B T hT (Over.mk (𝟙 (B.obj hT))))

end AlgebraicGeometry.Space

end
