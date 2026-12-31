/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleCoveringFamily
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Pushouts.DerivedPushoutEtaleBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.PullbackPushforward
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OpenSubspace
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherence.EtaleLocal

/-!
# Properties of complexes that are local for the étale topology

Let `φ i : U i ⟶ X` be étale morphisms of algebraic spaces whose images cover `|X|`.  For an object
`E` of `D(X)`, vanishing, the bounds on the cohomology sheaves, quasi-coherence, coherence (for `X`
locally Noetherian) and the support are checked on the restrictions `E|_{U i}`, and a morphism of
`D(X)` is an isomorphism if its restrictions are.  The derived direct image, the derived pullback
and the derived tensor product commute with étale restriction.

## Main results

* `DCAG.AlgebraicSpace.isZero_of_forall_isZero_pull`,
  `DCAG.AlgebraicSpace.isIso_of_forall_isIso_pull_map`,
  `DCAG.AlgebraicSpace.dqc_iff_and_isLE_iff_and_isGE_iff_forall_pull`
* `DCAG.AlgebraicSpace.forall_coh_homology_iff_forall_pull`
* `DCAG.AlgebraicSpace.supp_subset_iff_forall_supp_pull_subset`
* `DCAG.AlgebraicSpace.nonempty_push_comp_pull_iso_of_isEtale` and the statements after it
* `DCAG.AlgebraicSpace.exists_isAffine_isEtale_isSurjective` and the statements after it

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.4.
* [Stacks] The Stacks Project, Tags 03H4, 03H6, 03M0, 04ZK, 06LT, 07A4, 07UB and 08GE.

## Tags

étale localization, derived category, algebraic space, support
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u v

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

section Covering

variable {ι : Type v} {U : ι → AlgebraicSpaces B S hS} {φ : ∀ i, U i ⟶ X}

/-- The cohomology sheaf `Hⁿ(E)` is zero if `Hⁿ(E|_{U i})` is zero for étale morphisms
`U i ⟶ X` that cover `|X|`. -/
theorem isZero_homology_of_forall_isZero_homology_pull (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) (E : D B S hS X) (n : ℤ)
    (h : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ n).obj ((pull (φ i)).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj E) :=
  isZero_of_forall_isZero_etaleModulePullback_of_forall_mem_range hφ hcov _ fun i ↦
    (h i).of_iso ((pullCompHomologyFunctorIso (φ i) (hφ i) n).app E).symm

/-- **Lemma 2.4** (`lem:sites-local`), (1), objects: an object of `D(X)` is zero if its restrictions
along étale morphisms that cover `|X|` are zero.

Source statement: "If an object $E$ of $D(X)$ satisfies $E|_{U_i} = 0$ for all $i$, then $E$ is
zero." -/
@[paper Lan26m "lem:sites-local-zero" "(objects)"]
theorem isZero_of_forall_isZero_pull (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) (E : D B S hS X)
    (h : ∀ i, IsZero ((pull (φ i)).obj E)) : IsZero E :=
  isZero_of_isZero_homology E fun n ↦
    isZero_homology_of_forall_isZero_homology_pull hφ hcov E n fun i ↦
      (DerivedCategory.homologyFunctor _ n).map_isZero (h i)

/-- **Lemma 2.4** (`lem:sites-local`), (1), morphisms: a morphism of `D(X)` is an isomorphism if its
restrictions along étale morphisms that cover `|X|` are isomorphisms.

Source statement: "If a morphism of $D(X)$ restricts to an isomorphism on every $U_i$, then it is an
isomorphism." -/
@[paper Lan26m "lem:sites-local-zero" "(morphisms)"]
theorem isIso_of_forall_isIso_pull_map (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {E F : D B S hS X} (f : E ⟶ F)
    (h : ∀ i, IsIso ((pull (φ i)).map f)) : IsIso f := by
  refine (DerivedCategory.isIso_iff _ f).2 fun n ↦
    isIso_of_forall_isIso_etaleModulePullback_map hφ hcov _ fun i ↦ ?_
  have := h i
  exact (NatIso.isIso_map_iff (pullCompHomologyFunctorIso (φ i) (hφ i) n) f).1
    (inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor _ n).map ((pull (φ i)).map f))))

/-- **Lemma 2.4** (`lem:sites-local`), (1): for étale morphisms `U i ⟶ X` that cover `|X|`, an
object `E` of `D(X)` lies in `D_qc(X)`, in `D^{≤n}(X)`, in `D^{≥n}(X)` if and only if every
`E|_{U i}` lies in the corresponding subcategory.

Source statement: "An object $E$ of $D(X)$ lies in $D_{\operatorname{qc}}(X)$ (resp.\
$D^{\leq n}(X)$, $D^{\geq n}(X)$) if, and only if, every $E|_{U_i}$ lies in the corresponding
subcategory of $D(U_i)$." -/
@[paper Lan26m "lem:sites-local-zero"]
theorem dqc_iff_and_isLE_iff_and_isGE_iff_forall_pull (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) (E : D B S hS X) (n : ℤ) :
    (Dqc X E ↔ ∀ i, Dqc (U i) ((pull (φ i)).obj E)) ∧
      (E.IsLE n ↔ ∀ i, ((pull (φ i)).obj E).IsLE n) ∧
      (E.IsGE n ↔ ∀ i, ((pull (φ i)).obj E).IsGE n) := by
  have hz (m : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ m).obj E) ↔
      ∀ i, IsZero ((DerivedCategory.homologyFunctor _ m).obj ((pull (φ i)).obj E)) :=
    ⟨fun h i ↦ isZero_homology_pull_of_isFlat (φ i) (isFlat_of_isEtale B S hS (hφ i)) E m h,
      isZero_homology_of_forall_isZero_homology_pull hφ hcov E m⟩
  refine ⟨⟨fun h i ↦ derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (φ i) E h,
    fun h m ↦ isQuasicoherentOnSite_of_forall_etaleModulePullback hφ hcov _ fun i ↦
      .of_iso ((pullCompHomologyFunctorIso (φ i) (hφ i) m).app E) (h i m)⟩, ?_, ?_⟩
  · simp only [DerivedCategory.isLE_iff, hz]
    exact ⟨fun h i m hm ↦ h m hm i, fun h m hm i ↦ h i m hm⟩
  · simp only [DerivedCategory.isGE_iff, hz]
    exact ⟨fun h i m hm ↦ h m hm i, fun h m hm i ↦ h i m hm⟩

/-- **Lemma 2.4** (`lem:sites-local`), (2): for étale morphisms `U i ⟶ X` that cover `|X|` and `X`
locally Noetherian, an object `E` of `D_qc(X)` has coherent cohomology sheaves if and only if every
`E|_{U i}` does.

Source statement: "If $X$ is locally Noetherian, then an object $E$ of $D_{\operatorname{qc}}(X)$
has coherent cohomology sheaves if, and only if, every $E|_{U_i}$ does." -/
@[paper Lan26m "lem:sites-local-coherent"]
theorem forall_coh_homology_iff_forall_pull
    (hX : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {E : D B S hS X} (hE : Dqc X E) :
    (∀ n, coh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E)) ↔
      ∀ i n, coh (U i) ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS (U i).1 (U i).2) n).obj ((pull (φ i)).obj E)) := by
  refine ⟨fun h i n ↦ ?_, fun h n ↦ ?_⟩
  · exact coh_homology_pull_of_isFlat (φ i) (isFlat_of_isEtale B S hS (hφ i))
      (isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (U i).2 X.2 (φ i).hom
        (isLocallyOfFiniteType_of_isEtale' B S hS (φ i).hom (hφ i)) hX) E n (h n)
  · have hc := isCoherent_of_forall_isCoherent_etaleModulePullback hX hφ hcov _ (hE n) fun i ↦
      let e := (pullCompHomologyFunctorIso (φ i) (hφ i) n).app E
      { toIsQuasicoherentOnSite := .of_iso e (h i n).1
        toIsCoherentOnSite := DCAG.SheafOfModules.isCoherentOnSite_of_iso e (h i n).2 }
    exact ⟨hc.toIsQuasicoherentOnSite, hc.toIsCoherentOnSite⟩

/-- **Lemma 2.4** (`lem:sites-local`), (3): for étale morphisms `φ i : U i ⟶ X` that cover `|X|` and
a closed subset `T` of `|X|`, an object `E` of `D(X)` is supported in `T` if and only if every
`E|_{U i}` is supported in `|φ i|⁻¹(T)`.

Source statement: "Let $T \subseteq |X|$ be closed. An object $E$ of $D(X)$ is supported in $T$ if,
and only if, $E|_{U_i}$ is supported in $|\varphi_i|^{-1}(T)$ for every $i$." -/
@[paper Lan26m "lem:sites-local-support"]
theorem supp_subset_iff_forall_supp_pull_subset (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {T : Set (Pts X)} (hT : IsClosed T)
    (E : D B S hS X) :
    supp X E ⊆ T ↔ ∀ i, supp (U i) ((pull (φ i)).obj E) ⊆ ptsMap (φ i) ⁻¹' T := by
  -- the open subspace `V` of `X` with `|V| = |X| ∖ T`, and its intersections with the `U i`
  let j := openPointsSubspaceHom B S hS _ Tᶜ hT.isOpen_compl
  have hj := Openness.isOpenImmersion_openPointsSubspaceHom Tᶜ hT.isOpen_compl
  have hr : Set.range (ptsMap j) = Tᶜ :=
    Openness.range_ptsMap_openPointsSubspaceHom Tᶜ hT.isOpen_compl
  have hV (i : ι) : IsZero ((pull (pullback.fst (φ i) j)).obj ((pull (φ i)).obj E)) ↔
      IsZero ((pull (pullback.snd (φ i) j)).obj ((pull j).obj E)) :=
    ((smallEtaleDerivedModulePullbackSquareIso B S hS (φ i) j (pullback.snd (φ i) j)
      (pullback.fst (φ i) j) pullback.condition ≪≫
        (smallEtaleDerivedModulePullbackCompIso B S hS _ j).symm).app E).isZero_iff
  rw [← cohomologySupportedOn_iff_supp_subset, cohomologySupportedOn_iff_isZero_pull j hj hr]
  have hi (i : ι) := cohomologySupportedOn_iff_isZero_pull (pullback.fst (φ i) j)
    (isOpenImmersion_of_isPullback B S hS (IsPullback.of_hasPullback (φ i) j).flip hj)
    (range_pointsMap_fst_eq_compl_preimage (φ i) j hr) ((pull (φ i)).obj E)
  simp only [← cohomologySupportedOn_iff_supp_subset, hi, hV]
  refine ⟨fun h i ↦ (pull _).map_isZero h, isZero_of_forall_isZero_pull
    (φ := fun i ↦ pullback.snd (φ i) j) (fun i ↦ ?_) (fun x ↦ ?_) _⟩
  · exact isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback (φ i) j) (hφ i)
  · obtain ⟨i, y, hy⟩ := hcov (ptsMap j x)
    obtain ⟨z, -, hz⟩ := exists_points_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback (φ i) j)) y x hy
    exact ⟨i, z, hz⟩

end Covering

section Functors

variable {Y Y' U : AlgebraicSpaces B S hS} {f : Y ⟶ X} {φ : U ⟶ X} {q : Y' ⟶ Y} {p : Y' ⟶ U}

/-- **Lemma 2.4** (`lem:sites-local`), (4), derived direct image: for a cartesian square
`Y' = Y ×_X U` with `φ : U ⟶ X` étale and projections `q` and `p`, there is an isomorphism
`(Rf_*M)|_U ≅ Rp_*(M|_{Y'})`, natural in `M ∈ D(Y)` (Stacks, Tag 08GE).

Source statement: "Let $f\colon Y \to X$ be a morphism of algebraic spaces,
$\varphi\colon U \to X$ an \'{e}tale morphism, and $p\colon Y \times_X U \to U$ the projection. For
$M \in D(Y)$ [...], there are natural isomorphisms: [...]
$(\mathbf{R}f_\ast M)|_U \cong \mathbf{R}p_\ast(M|_{Y \times_X U})$ [...]." -/
@[paper Lan26m "lem:sites-local-functors"]
theorem nonempty_push_comp_pull_iso_of_isEtale (sq : IsPullback q p f φ)
    (hφ : IsEtale B S hS φ.hom) : Nonempty (push f ⋙ pull φ ≅ pull q ⋙ push p) :=
  ⟨NatIso.ofComponents
    (fun M ↦ @asIso _ _ _ _ (smallEtaleDerivedModuleBaseChangeMap B S hS f φ p q sq.w M)
      (isIso_smallEtaleDerivedModuleBaseChangeMap f φ p q sq hφ M))
    fun g ↦ smallEtaleDerivedModuleBaseChangeMap_naturality B S hS f φ p q sq.w g⟩

/-- **Lemma 2.4** (`lem:sites-local`), (4), derived pullback: for a commutative square
`φ ∘ p = f ∘ q`, there is an isomorphism `(Lf^*E)|_{Y'} ≅ Lp^*(E|_U)`, natural in `E ∈ D(X)`.  The
printed statement is for the fiber product `Y' = Y ×_X U` with `φ` étale.

Source statement: "[...] $(\mathbf{L}f^\ast E)|_{Y \times_X U} \cong \mathbf{L}p^\ast(E|_U)$
[...]." -/
@[paper Lan26m "lem:sites-local-functors" "(derived pullback)"]
theorem nonempty_pull_comp_pull_iso (sq : CommSq q p f φ) :
    Nonempty (pull f ⋙ pull q ≅ pull φ ⋙ pull p) :=
  ⟨smallEtaleDerivedModulePullbackSquareIso B S hS f φ p q sq.w ≪≫
    (smallEtaleDerivedModulePullbackCompIso B S hS p φ).symm⟩

/-- **Lemma 2.4** (`lem:sites-local`), (4), derived tensor product: there is an isomorphism
`(E ⊗^L F)|_U ≅ E|_U ⊗^L F|_U`, natural in `E` and `F` in `D(X)` (Stacks, Tag 07A4).  The printed
statement is for an étale morphism `φ : U ⟶ X`.

Source statement: "[...] $(E \otimes^{\mathbf{L}} F)|_U \cong E|_U \otimes^{\mathbf{L}} F|_U$." -/
@[paper Lan26m "lem:sites-local-functors" "(derived tensor product)"]
theorem nonempty_uncurry_tensor_comp_pull_iso (φ : U ⟶ X) :
    Nonempty (Functor.uncurry.obj (tensor X) ⋙ pull φ ≅
      (pull φ).prod (pull φ) ⋙ Functor.uncurry.obj (tensor U)) :=
  ⟨smallEtaleDerivedPullbackTensorIso φ⟩

end Functors

section Affine

/-- **Lemma 2.4** (`lem:sites-local`), (5), existence: a quasi-compact algebraic space has a
surjective étale morphism from an affine scheme (Stacks, Tag 03H6).

Source statement: "If $X$ is quasi-compact, then there exists a surjective \'{e}tale morphism
$\operatorname{Spec}(A) \to X$." -/
@[paper Lan26m "lem:sites-local-affine" "(existence)"]
theorem exists_isAffine_isEtale_isSurjective (hX : IsQuasiCompactSpace B S hS X.1) :
    ∃ (U : BigFppfOver B S hS) (f : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧ IsEtale B S hS f.hom ∧
        IsSurjective B S hS f.hom := by
  obtain ⟨U, f, hU, hf, hfe⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  exact ⟨U, ObjectProperty.homMk f, hU, hfe,
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U f).1 hf⟩

/-- **Lemma 2.4** (`lem:sites-local`), (5), rings: if `Spec(A)` has an étale morphism to a locally
Noetherian algebraic space, then the ring `A` is Noetherian.  The printed statement is for a
surjective étale morphism to a Noetherian algebraic space.

Source statement: "If $X$ is Noetherian, then the ring $A$ of every such morphism is
Noetherian." -/
@[paper Lan26m "lem:sites-local-affine" "(Noetherian ring)"]
theorem isNoetherianRing_of_isEtale
    (hX : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (f : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X) (hf : IsEtale B S hS f.hom) :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)
      X.2).1 hX U f.hom ((isEtale_iff_presheaf_of_yoneda B S hS f.hom).1 hf)
  IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩

/-- **Lemma 2.4** (`lem:sites-local`), (5): a quasi-compact and quasi-separated algebraic space
which is étale over a Noetherian algebraic space is Noetherian (Stacks, Tags 06LT and 04ZK).

Source statement: "In this case, every quasi-compact quasi-separated algebraic space \'{e}tale over
$X$ is Noetherian." -/
@[paper Lan26m "lem:sites-local-affine"]
theorem isNoetherianSpace_of_isEtale_of_isQuasiCompactSpace (hX : IsNoetherianSpace X)
    {Y : AlgebraicSpaces B S hS} (hY : IsQuasiCompactSpace B S hS Y.1)
    (hY' : IsQuasiSeparatedSpace Y) (s : Y ⟶ X) (hs : IsEtale B S hS s.hom) :
    IsNoetherianSpace Y :=
  ⟨hY, hY', isLocallyNoetherian_of_isLocallyOfFiniteType B S hS Y.2 X.2 s.hom
    (isLocallyOfFiniteType_of_isEtale' B S hS s.hom hs) hX.2.2⟩

end Affine

end DCAG.AlgebraicSpace
