/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentFromSpaceBaseEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.QuasicoherentFromSpaceBaseEssSurj

/-!
# Descent of quasi-coherent modules along an étale covering, by a groupoid

Let $\varphi \colon U \to X$ be an étale covering of an algebraic space and $(U, R, s, t, c)$ a
groupoid with $R = U \times_X U$. The pullback along $\varphi$ is an equivalence of the
quasi-coherent modules on $X$ with those on the groupoid.

## Main results

* `AlgebraicGeometry.Space.isEquivalence_quasicoherentFromSpaceBase`: this equivalence.

## References

* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {A : AlgebraicSpaces B S hS} (G : GroupoidInAlgebraicSpaces B S hS A)
  {X : AlgebraicSpaces B S hS}

/-- The pullback of the canonical morphism $t^*\varphi^*M \to s^*\varphi^*M$ along $v \colon P \to
R$ is the identification for $\varphi \circ t \circ v = \varphi \circ s \circ v$. -/
private theorem reindex_spaceBaseDescent_eq_unflatten (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) (M : Modules.{u, u} B S hS X.1 X.2)
    {P : AlgebraicSpaces B S hS} (v : P ⟶ G.arrows)
    (h' : (v ≫ G.target) ≫ φ = (v ≫ G.source) ≫ φ) :
    modulePullbackReindex v (spaceBaseDescent B S hS G φ hφ M) =
      modulePullbackUnflatten φ (pullbackTransport M h') := by
  rw [← modulePullbackFlatten_reindex_spaceBaseDescent B S hS G φ hφ M v h',
    modulePullbackUnflatten_flatten]

/-- For $v \colon P \to R$, the canonical isomorphism $(t \circ v)^*\varphi^*M \cong (s \circ
v)^*\varphi^*M$ is the pullback of the canonical descent datum. -/
private theorem canonicalComparison_hom_eq_reindex_spaceBaseDescent (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) (M : Modules.{u, u} B S hS X.1 X.2)
    {P : AlgebraicSpaces B S hS} (v : P ⟶ G.arrows)
    (hab : (v ≫ G.target) ≫ φ = (v ≫ G.source) ≫ φ) :
    (QuasiCoherentDescent.canonicalComparison (v ≫ G.target) (v ≫ G.source) φ φ hab M).hom =
      modulePullbackReindex v (spaceBaseDescent B S hS G φ hφ M) := by
  rw [canonicalComparison_hom_eq_unflatten,
    reindex_spaceBaseDescent_eq_unflatten B S hS G φ hφ M v hab]

/-- Let $\psi \colon \varphi^*M \to \varphi^*N$ be compatible with the canonical descent data. For
$v \colon P \to R$ with $a = t \circ v$ and $b = s \circ v$, the pullbacks $a^*\psi$ and $b^*\psi$
agree under the canonical isomorphisms. -/
private theorem map_comp_canonicalComparison_hom (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) {M N : Modules.{u, u} B S hS X.1 X.2}
    (ψ : (modulePullback B S hS φ).obj M ⟶ (modulePullback B S hS φ).obj N)
    (hψ : spaceBaseDescent B S hS G φ hφ M ≫ (modulePullback B S hS G.source).map ψ =
      (modulePullback B S hS G.target).map ψ ≫ spaceBaseDescent B S hS G φ hφ N)
    {P : AlgebraicSpaces B S hS} (v : P ⟶ G.arrows) {a b : P ⟶ G.objects}
    (ha : v ≫ G.target = a) (hb : v ≫ G.source = b) (hab : a ≫ φ = b ≫ φ) :
    (modulePullback B S hS a).map ψ ≫
        (QuasiCoherentDescent.canonicalComparison a b φ φ hab N).hom =
      (QuasiCoherentDescent.canonicalComparison a b φ φ hab M).hom ≫
        (modulePullback B S hS b).map ψ := by
  subst ha
  subst hb
  rw [canonicalComparison_hom_eq_reindex_spaceBaseDescent B S hS G φ hφ N v hab,
    canonicalComparison_hom_eq_reindex_spaceBaseDescent B S hS G φ hφ M v hab,
    ← transitionReindex_eq_modulePullbackReindex,
    ← transitionReindex_eq_modulePullbackReindex,
    ← groupoidPullbackTransition_eq_transitionReindex,
    ← groupoidPullbackTransition_eq_transitionReindex]
  exact groupoidPullbackTransition_naturality B S hS G ψ hψ v

section Functor

variable (φ : G.objects ⟶ X) (hφet : IsEtale B S hS φ.hom)
  (hφ : G.target ≫ φ = G.source ≫ φ)

/-- The morphism $\varphi^*M \to \varphi^*N$ which underlies a morphism of modules on the groupoid.
-/
private def spaceBaseHomPullback {M N : QuasicoherentSheaves.{u, u} B S hS X.obj X.property}
    (θ : spaceBaseObj B S hS G φ hφ M ⟶ spaceBaseObj B S hS G φ hφ N) :
    (modulePullback B S hS φ).obj M.obj ⟶ (modulePullback B S hS φ).obj N.obj :=
  θ.hom

/-- The morphism $\varphi^*M \to \varphi^*N$ which underlies a morphism of modules on the groupoid
is compatible with the canonical descent data. -/
private theorem spaceBaseHomPullback_comm
    {M N : QuasicoherentSheaves.{u, u} B S hS X.obj X.property}
    (θ : spaceBaseObj B S hS G φ hφ M ⟶ spaceBaseObj B S hS G φ hφ N) :
    spaceBaseDescent B S hS G φ hφ M.obj ≫
        (modulePullback B S hS G.source).map (spaceBaseHomPullback B S hS G φ hφ θ) =
      (modulePullback B S hS G.target).map (spaceBaseHomPullback B S hS G φ hφ θ) ≫
        spaceBaseDescent B S hS G φ hφ N.obj := by
  have h := QuasicoherentModule.compatible_hom θ
  rwa [QuasicoherentModule.Compatible, spaceBaseObj_alpha, spaceBaseObj_alpha] at h

/-- Let $R = U \times_X U$. Two morphisms $a, b \colon P \to U$ with $\varphi \circ a = \varphi
\circ b$ are $t \circ v$ and $s \circ v$ for a morphism $v \colon P \to R$. -/
private theorem exists_comp_target_comp_source_eq
    (hpb : IsPullback G.target.hom G.source.hom φ.hom φ.hom)
    {P : AlgebraicSpaces B S hS} (a b : P ⟶ G.objects) (hab : a ≫ φ = b ≫ φ) :
    ∃ v : P ⟶ G.arrows, v ≫ G.target = a ∧ v ≫ G.source = b := by
  refine ⟨ObjectProperty.homMk (hpb.lift a.hom b.hom ?_), ?_, ?_⟩
  · exact congrArg (fun f : P ⟶ X ↦ f.hom) hab
  · exact ObjectProperty.hom_ext _ (hpb.lift_fst _ _ _)
  · exact ObjectProperty.hom_ext _ (hpb.lift_snd _ _ _)

/-- A morphism of algebraic spaces with representable source is representable. -/
theorem relativelyRepresentable_of_representableSource {P Z : AlgebraicSpaces B S hS}
    (ψ : P ⟶ Z) (W : BigFppfOver B S hS) (e : yoneda.obj W ≅ P.1) :
    yoneda.relativelyRepresentable ψ.hom := by
  have key : yoneda.relativelyRepresentable (e.inv ≫ e.hom ≫ ψ.hom) :=
    MorphismProperty.comp_mem _ _ _
      (Functor.relativelyRepresentable.of_isIso yoneda e.inv)
      (relativelyRepresentable_of_isAlgebraicSpace B S hS Z.2 (e.hom ≫ ψ.hom))
  simpa using key

/-- If $\varphi$ is an étale covering, the pullback functor to the modules on the groupoid is
faithful. -/
private theorem faithful_quasicoherentFromSpaceBase_of_isEtaleCovering
    (hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ G.objects.1) (fun _ ↦ φ.hom)) :
    (quasicoherentFromSpaceBase B S hS G φ hφ).Faithful :=
  have : (modulePullback B S hS φ).Faithful :=
    ⟨fun {_ _} χ χ' h ↦
      QuasiCoherentDescent.modulePullback_map_injective_of_isEtaleCovering B S hS
        (fun _ : Unit ↦ G.objects) (fun _ ↦ φ) hcov χ χ' fun _ ↦ h⟩
  faithful_quasicoherentFromSpaceBase B S hS G φ hφ

/-- The pullback functor to the modules on the groupoid is full if the morphisms of modules descend
along $\varphi$. -/
private theorem full_quasicoherentFromSpaceBase
    (hdesc : ∀ (M N : Modules.{u, u} B S hS X.1 X.2)
      (ψ : (modulePullback B S hS φ).obj M ⟶ (modulePullback B S hS φ).obj N),
      (∀ (P : AlgebraicSpaces B S hS) (v : P ⟶ G.arrows)
          (hab : (v ≫ G.target) ≫ φ = (v ≫ G.source) ≫ φ),
          (modulePullback B S hS (v ≫ G.target)).map ψ ≫
              (QuasiCoherentDescent.canonicalComparison (v ≫ G.target) (v ≫ G.source) φ φ
                hab N).hom =
            (QuasiCoherentDescent.canonicalComparison (v ≫ G.target) (v ≫ G.source) φ φ
                hab M).hom ≫
              (modulePullback B S hS (v ≫ G.source)).map ψ) →
        ∃ χ : M ⟶ N, (modulePullback B S hS φ).map χ = ψ) :
    (quasicoherentFromSpaceBase B S hS G φ hφ).Full where
  map_surjective {M N} θ := by
    obtain ⟨χ, hχ⟩ := hdesc M.obj N.obj (spaceBaseHomPullback B S hS G φ hφ θ)
      fun _ v hab ↦ map_comp_canonicalComparison_hom B S hS G φ hφ
        (spaceBaseHomPullback B S hS G φ hφ θ)
        (spaceBaseHomPullback_comm B S hS G φ hφ θ) v rfl rfl hab
    refine ⟨ObjectProperty.homMk χ, QuasicoherentModule.Hom.ext ?_⟩
    rw [quasicoherentFromSpaceBase_map, spaceBaseHom_hom]
    exact hχ

include hφet in
/-- If $\varphi$ is an étale covering and $R = U \times_X U$, the pullback functor to
the modules on the groupoid is full. -/
private theorem full_quasicoherentFromSpaceBase_of_isPullback
    (hpb : IsPullback G.target.hom G.source.hom φ.hom φ.hom)
    (hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ G.objects.1) (fun _ ↦ φ.hom)) :
    (quasicoherentFromSpaceBase B S hS G φ hφ).Full :=
  full_quasicoherentFromSpaceBase B S hS G φ hφ fun _ _ ψ hψ ↦
    QuasiCoherentDescent.exists_modulePullback_map_eq_of_dominated B S hS φ hφet hcov ψ
      fun P a b hab ↦ by
        obtain ⟨v, rfl, rfl⟩ := exists_comp_target_comp_source_eq B S hS G φ hpb a b hab
        exact hψ P v hab

include hφet in
/-- If $\varphi$ is an étale covering and $R = U \times_X U$, the pullback functor from
the quasi-coherent modules on $X$ to those on the groupoid is an equivalence ([Stacks, Tag 03M3]).
-/
@[stacks 03M3 "the equivalence, for a target which is an algebraic space"]
theorem isEquivalence_quasicoherentFromSpaceBase
    (hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ G.objects.1) (fun _ ↦ φ.hom))
    (hpb : IsPullback G.target.hom G.source.hom φ.hom φ.hom) :
    (quasicoherentFromSpaceBase B S hS G φ hφ).IsEquivalence := by
  have := full_quasicoherentFromSpaceBase_of_isPullback B S hS G φ hφet hφ hpb hcov
  have := faithful_quasicoherentFromSpaceBase_of_isEtaleCovering B S hS G φ hφ hcov
  have : (quasicoherentFromSpaceBase B S hS G φ hφ).EssSurj :=
    ⟨exists_spaceBaseObj_iso B S hS G φ hφet hφ hcov hpb⟩
  exact { }

end Functor

end AlgebraicGeometry.Space
