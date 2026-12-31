/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentFromSpaceBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentModules
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EquivariantQuasicoherentPullback.NamedFlattening
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import Mathlib.RingTheory.Etale.Finite

/-!
# The descent datum of a pulled back module on a groupoid

Let $(U, R, s, t, c)$ be a groupoid in algebraic spaces and $\varphi \colon U \to X$ a morphism with
$\varphi \circ t = \varphi \circ s$. For a quasi-coherent module $M$ on $X$, the canonical
isomorphism $t^*\varphi^*M \cong s^*\varphi^*M$ makes $\varphi^*M$ a quasi-coherent module on the
groupoid.

## Main definitions

* `AlgebraicGeometry.Space.spaceBaseDescent`: the morphism $t^*\varphi^*M \to s^*\varphi^*M$.
* `AlgebraicGeometry.Space.quasicoherentModuleOfSpaceBase`: the quasi-coherent module on the
  groupoid.

## Main results

* `AlgebraicGeometry.Space.spaceBaseDescent_cocycle`: the cocycle condition.
* `AlgebraicGeometry.Space.spaceBaseDescent_unit`: the condition at the identities.

## References

* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 0441](https://stacks.math.columbia.edu/tag/0441)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {A : AlgebraicSpaces B S hS} (G : GroupoidInAlgebraicSpaces B S hS A)
  {X : AlgebraicSpaces B S hS}

/-- The canonical morphism $t^*\varphi^*M \to s^*\varphi^*M$ of a module $M$ on $X$, for $\varphi
\circ t = \varphi \circ s$. -/
def spaceBaseDescent (φ : G.objects ⟶ X) (hφ : G.target ≫ φ = G.source ≫ φ)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (modulePullback B S hS G.target).obj ((modulePullback B S hS φ).obj M) ⟶
      (modulePullback B S hS G.source).obj ((modulePullback B S hS φ).obj M) :=
  modulePullbackUnflatten φ (pullbackTransport M hφ)

/-- As a morphism $(\varphi \circ t)^*M \to (\varphi \circ s)^*M$, the canonical morphism is the
identification for $\varphi \circ t = \varphi \circ s$. -/
theorem modulePullbackFlatten_spaceBaseDescent (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) (M : Modules.{u, u} B S hS X.1 X.2) :
    modulePullbackFlatten φ (spaceBaseDescent B S hS G φ hφ M) = pullbackTransport M hφ :=
  modulePullbackFlatten_unflatten φ (pullbackTransport M hφ)

/-- The pullback of the canonical morphism along $f \colon Y \to R$ is the identification for
$\varphi \circ t \circ f = \varphi \circ s \circ f$. -/
theorem modulePullbackFlatten_reindex_spaceBaseDescent (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) (M : Modules.{u, u} B S hS X.1 X.2)
    {Y : AlgebraicSpaces B S hS} (f : Y ⟶ G.arrows)
    (h' : (f ≫ G.target) ≫ φ = (f ≫ G.source) ≫ φ) :
    modulePullbackFlatten φ (modulePullbackReindex f (spaceBaseDescent B S hS G φ hφ M)) =
      pullbackTransport M h' := by
  rw [modulePullbackFlatten_reindex B S hS f φ,
    modulePullbackFlatten_spaceBaseDescent, pullbackTransport_eq_eqToHom,
    modulePullbackReindex_eqToHom f M hφ, pullbackTransport_eq_eqToHom]

/-- The pullback of the canonical morphism along $f \colon Y \to R$ is the identification of $c^*M$
and $d^*M$, for $c = \varphi \circ t \circ f$ and $d = \varphi \circ s \circ f$. -/
theorem modulePullbackFlatten'_reindex_spaceBaseDescent (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) (M : Modules.{u, u} B S hS X.1 X.2)
    {Y : AlgebraicSpaces B S hS} (f : Y ⟶ G.arrows) {c d : Y ⟶ X}
    (hc : (f ≫ G.target) ≫ φ = c) (hd : (f ≫ G.source) ≫ φ = d) (e : c = d) :
    modulePullbackFlatten' φ hc hd
        (modulePullbackReindex f (spaceBaseDescent B S hS G φ hφ M)) =
      pullbackTransport M e := by
  have h' : (f ≫ G.target) ≫ φ = (f ≫ G.source) ≫ φ := by
    rw [Category.assoc, Category.assoc, hφ]
  rw [modulePullbackFlatten'_eq_comp,
    modulePullbackFlatten_reindex_spaceBaseDescent B S hS G φ hφ M f h',
    pullbackTransport_comp M h' hd (h'.trans hd),
    pullbackTransport_comp M hc.symm (h'.trans hd) e]

/-- For equal morphisms $c_0 = c_1 = \dots = c_5$ to $X$, the composite of the five identifications
of the pullbacks is the identification for $c_0 = c_5$. -/
private theorem pullbackTransport_comp₅ {Y : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS X.1 X.2) {c₀ c₁ c₂ c₃ c₄ c₅ : Y ⟶ X} (e₀₁ : c₀ = c₁) (e₁₂ : c₁ = c₂)
    (e₂₃ : c₂ = c₃) (e₃₄ : c₃ = c₄) (e₄₅ : c₄ = c₅) (e₀₅ : c₀ = c₅) :
    pullbackTransport M e₀₁ ≫ pullbackTransport M e₁₂ ≫ pullbackTransport M e₂₃ ≫
      pullbackTransport M e₃₄ ≫ pullbackTransport M e₄₅ = pullbackTransport M e₀₅ := by
  rw [pullbackTransport_comp M e₃₄ e₄₅ (e₃₄.trans e₄₅),
    pullbackTransport_comp M e₂₃ _ (e₂₃.trans (e₃₄.trans e₄₅)),
    pullbackTransport_comp M e₁₂ _ (e₁₂.trans (e₂₃.trans (e₃₄.trans e₄₅))),
    pullbackTransport_comp M e₀₁ _ e₀₅]

/-- Let $p, q, r \colon Y \to R$ satisfy $t \circ r = t \circ p$, $s \circ p = t \circ q$ and
$s \circ r = s \circ q$.  The pullback of the canonical morphism along $r$ is the composite of those
along $p$ and $q$. -/
private theorem modulePullbackReindex_spaceBaseDescent_comp (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) (M : Modules.{u, u} B S hS X.1 X.2)
    {Y : AlgebraicSpaces B S hS} (p q r : Y ⟶ G.arrows) (ht : r ≫ G.target = p ≫ G.target)
    (hm : p ≫ G.source = q ≫ G.target) (hs : r ≫ G.source = q ≫ G.source) :
    modulePullbackReindex r (spaceBaseDescent B S hS G φ hφ M) =
      pullbackTransport ((modulePullback B S hS φ).obj M) ht ≫
        (modulePullbackReindex p (spaceBaseDescent B S hS G φ hφ M) ≫
          pullbackTransport ((modulePullback B S hS φ).obj M) hm ≫
          modulePullbackReindex q (spaceBaseDescent B S hS G φ hφ M)) ≫
        pullbackTransport ((modulePullback B S hS φ).obj M) hs.symm := by
  have K (a : Y ⟶ G.arrows) (b : G.arrows ⟶ G.objects) : (a ≫ b) ≫ φ = a ≫ b ≫ φ :=
    Category.assoc _ _ _
  have e (a : Y ⟶ G.arrows) : a ≫ G.target ≫ φ = a ≫ G.source ≫ φ := by rw [hφ]
  have e₀₁ : r ≫ G.target ≫ φ = p ≫ G.target ≫ φ := by rw [← K, ← K, ht]
  have e₂₃ : p ≫ G.source ≫ φ = q ≫ G.target ≫ φ := by rw [← K, ← K, hm]
  have e₄₅ : q ≫ G.source ≫ φ = r ≫ G.source ≫ φ := by rw [← K, ← K, hs]
  refine modulePullbackFlatten'_injective φ (K r G.target) (K r G.source) ?_
  refine (modulePullbackFlatten'_reindex_spaceBaseDescent B S hS G φ hφ M r _ _ (e r)).trans
    ((pullbackTransport_comp₅ B S hS M e₀₁ (e p) e₂₃ (e q) e₄₅ (e r)).symm.trans ?_)
  refine (comp₅_congr
    (modulePullbackFlatten'_pullbackTransport φ (K r _) (K p _) ht M e₀₁).symm
    (modulePullbackFlatten'_reindex_spaceBaseDescent B S hS G φ hφ M p (K p _) (K p _) (e p)).symm
    (modulePullbackFlatten'_pullbackTransport φ (K p _) (K q _) hm M e₂₃).symm
    (modulePullbackFlatten'_reindex_spaceBaseDescent B S hS G φ hφ M q (K q _) (K q _) (e q)).symm
    (modulePullbackFlatten'_pullbackTransport φ (K q _) (K r _) hs.symm M e₄₅).symm).trans ?_
  exact (modulePullbackFlatten'_comp₅ φ _ _ _ _ _ _ _ _ _ _ _).symm.trans
    (congrArg (modulePullbackFlatten' φ _ _) (comp_assoc₅ _ _ _ _ _).symm)

/-- The canonical descent datum satisfies the cocycle condition ([Stacks, Tag 0441]). -/
theorem spaceBaseDescent_cocycle (φ : G.objects ⟶ X) (hφ : G.target ≫ φ = G.source ≫ φ)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    groupoidPullbackTransition B S hS G ((modulePullback B S hS φ).obj M)
        (spaceBaseDescent B S hS G φ hφ M) G.comp =
      groupoidTransitionComposite B S hS G ((modulePullback B S hS φ).obj M)
        (spaceBaseDescent B S hS G φ hφ M) := by
  rw [groupoidPullbackTransition_eq_transitionReindex,
    transitionReindex_eq_modulePullbackReindex, groupoidTransitionComposite_eq,
    transitionComposite_eq_comp]
  exact modulePullbackReindex_spaceBaseDescent_comp B S hS G φ hφ M _ _ _
    (GroupoidInAlgebraicSpaces.comp_comp_target G)
    (GroupoidInAlgebraicSpaces.firstArrow_comp_source G)
    (GroupoidInAlgebraicSpaces.comp_comp_source G)

/-- The canonical descent datum satisfies the condition at the identities ([Stacks, Tag 0441]). -/
theorem spaceBaseDescent_unit (φ : G.objects ⟶ X) (hφ : G.target ≫ φ = G.source ≫ φ)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    groupoidPullbackTransition B S hS G ((modulePullback B S hS φ).obj M)
        (spaceBaseDescent B S hS G φ hφ M) (GroupoidInAlgebraicSpaces.identityArrow G) =
      pullbackTransport ((modulePullback B S hS φ).obj M)
        ((GroupoidInAlgebraicSpaces.identityArrow_comp_target G).trans
          (GroupoidInAlgebraicSpaces.identityArrow_comp_source G).symm) := by
  have ee : GroupoidInAlgebraicSpaces.identityArrow G ≫ G.target ≫ φ =
      GroupoidInAlgebraicSpaces.identityArrow G ≫ G.source ≫ φ := by rw [hφ]
  have K₀ : (GroupoidInAlgebraicSpaces.identityArrow G ≫ G.target) ≫ φ =
      GroupoidInAlgebraicSpaces.identityArrow G ≫ G.target ≫ φ := Category.assoc _ _ _
  have K₁ : (GroupoidInAlgebraicSpaces.identityArrow G ≫ G.source) ≫ φ =
      GroupoidInAlgebraicSpaces.identityArrow G ≫ G.source ≫ φ := Category.assoc _ _ _
  apply modulePullbackFlatten'_injective φ K₀ K₁
  rw [groupoidPullbackTransition_eq_transitionReindex,
    transitionReindex_eq_modulePullbackReindex,
    modulePullbackFlatten'_reindex_spaceBaseDescent B S hS G φ hφ M
      (GroupoidInAlgebraicSpaces.identityArrow G) K₀ K₁ ee,
    modulePullbackFlatten'_pullbackTransport φ K₀ K₁ _ M ee]

/-- The canonical morphism $t^*\varphi^*M \to s^*\varphi^*M$ is natural in $M$. -/
theorem spaceBaseDescent_naturality (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) {M N : Modules.{u, u} B S hS X.1 X.2} (ψ : M ⟶ N) :
    spaceBaseDescent B S hS G φ hφ M ≫
        (modulePullback B S hS G.source).map ((modulePullback B S hS φ).map ψ) =
      (modulePullback B S hS G.target).map ((modulePullback B S hS φ).map ψ) ≫
        spaceBaseDescent B S hS G φ hφ N :=
  modulePullbackUnflatten_naturality φ ψ (pullbackTransport M hφ) (pullbackTransport N hφ)
    (pullbackTransport_naturality ψ hφ).symm

/-- The quasi-coherent module on the groupoid defined by $\varphi^*M$ and the canonical descent
datum, for a quasi-coherent module $M$ on $X$ ([Stacks, Tag 03M3]). -/
@[stacks 03M3 "the descent datum, for a target which is an algebraic space"]
def quasicoherentModuleOfSpaceBase (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) : QuasicoherentModule B S hS G where
  F := ⟨(modulePullback B S hS φ).obj M,
    isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS φ M hM⟩
  alpha := spaceBaseDescent B S hS G φ hφ M
  cocycle := spaceBaseDescent_cocycle B S hS G φ hφ M
  unit := spaceBaseDescent_unit B S hS G φ hφ M

/-- The descent datum of `quasicoherentModuleOfSpaceBase` is the canonical one. -/
theorem quasicoherentModuleOfSpaceBase_alpha (φ : G.objects ⟶ X)
    (hφ : G.target ≫ φ = G.source ≫ φ)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) :
    (quasicoherentModuleOfSpaceBase B S hS G φ hφ M hM).alpha =
      spaceBaseDescent B S hS G φ hφ M :=
  rfl

end AlgebraicGeometry.Space
