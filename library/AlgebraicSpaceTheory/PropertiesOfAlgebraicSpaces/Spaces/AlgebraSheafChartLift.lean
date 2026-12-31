/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlgebraSheafChartLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafChartCartesian

/-!
# Ring maps out of the sections of a quasi-coherent algebra over an affine chart

Let $\mathcal A$ be a quasi-coherent sheaf of $\mathcal O_F$-algebras on the small étale site of an
algebraic space $F$, and $U \to V$ a morphism of affine étale charts. Since $\mathcal A(U) =
\mathcal O(U) \otimes_{\mathcal O(V)} \mathcal A(V)$, a ring map out of $\mathcal A(U)$ is a pair of
ring maps out of $\mathcal O(U)$ and $\mathcal A(V)$ which agree on $\mathcal O(V)$.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.exists_chartLift`: the ring map exists.
* `AlgebraicGeometry.Space.AlgebraSheaf.ringHom_ext_chart`: it is unique.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

namespace AlgebraSheaf

variable (A : AlgebraSheaf.{u, u} B S hS F hF)

/-- A section of the underlying module as a section of the algebra. -/
abbrev modToRing (U : SmallEtale B S hS F) :
    A.underlyingModule.val.obj (op U) → A.right.obj.obj (op U) := fun x ↦ x

variable {A}

/-- A ring map out of $\mathcal A(U)$ is determined by its values on $\mathcal O(U)$ and on the
restrictions of the sections over a larger affine chart $V$. -/
theorem ringHom_ext_chart (hA : A.IsQuasicoherent) {U V : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (κ : U ⟶ V) {G : Type u} [CommRing G] {ψ ψ' : A.right.obj.obj (op U) →+* G}
    (h₁ : ∀ b, ψ (A.algebraMap (op U) b) = ψ' (A.algebraMap (op U) b))
    (h₂ : ∀ a, ψ (A.right.obj.map κ.op a) = ψ' (A.right.obj.map κ.op a)) : ψ = ψ' := by
  let := chartAlgebra (hF := hF) κ
  ext s
  obtain ⟨t, rfl⟩ := (bijective_sectionsBaseChange_of_isQuasicoherent A hA hV hU κ).2 s
  induction t using TensorProduct.inductionOn with
  | tmul b a =>
    rw [← sectionsBaseChange_tmul_eq A κ b a, map_mul, map_mul]
    exact congrArg₂ (· * ·) (h₁ b) (h₂ a)
  | add t₁ t₂ ih₁ ih₂ =>
    have e := map_add (sectionsBaseChange A.underlyingModule κ) t₁ t₂
    rw [e]
    exact (map_add ψ _ _).trans ((congrArg₂ (· + ·) ih₁ ih₂).trans (map_add ψ' _ _).symm)

/-- Let $\sigma \colon S \otimes_R M \to A$ be an additive bijection onto a ring, multiplicative for
a product on $M$.  An additive map $L$ from $S \otimes_R M$ to a ring which is multiplicative for
the same product induces a ring map out of $A$. -/
private theorem exists_ringHom_of_bijective_of_tmul {R S M A G : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [CommRing A] [CommRing G] (one : M)
    (mul : M → M → M) (σ : S ⊗[R] M →+ A) (hσ : Function.Bijective σ) (L : S ⊗[R] M →+ G)
    (hσ₁ : σ (1 ⊗ₜ one) = 1) (hL₁ : L (1 ⊗ₜ one) = 1)
    (hσm : ∀ b b' a a', σ ((b * b') ⊗ₜ mul a a') = σ (b ⊗ₜ a) * σ (b' ⊗ₜ a'))
    (hLm : ∀ b b' a a', L ((b * b') ⊗ₜ mul a a') = L (b ⊗ₜ a) * L (b' ⊗ₜ a')) :
    ∃ ψ : A →+* G, ∀ t, ψ (σ t) = L t := by
  let e := AddEquiv.ofBijective σ hσ
  have he (t) : e.symm (σ t) = t := e.symm_apply_apply t
  have hm (t t') : L (e.symm (σ t * σ t')) = L t * L t' := by
    induction t using TensorProduct.inductionOn with
    | tmul b a =>
      induction t' using TensorProduct.inductionOn with
      | tmul b' a' => rw [← hσm, he, hLm]
      | add t₁ t₂ ih₁ ih₂ => rw [map_add, mul_add, map_add, map_add, ih₁, ih₂, map_add, mul_add]
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, add_mul, map_add, map_add, ih₁, ih₂, map_add, add_mul]
  refine ⟨{ (L.comp e.symm.toAddMonoidHom : A →+ G) with
    map_one' := ?_
    map_mul' := fun s s' ↦ ?_ }, fun t ↦ congrArg L (he t)⟩
  · change L (e.symm 1) = 1
    rw [← hσ₁, he, hL₁]
  · obtain ⟨t, rfl⟩ := hσ.2 s
    obtain ⟨t', rfl⟩ := hσ.2 s'
    change L (e.symm (σ t * σ t')) = L (e.symm (σ t)) * L (e.symm (σ t'))
    rw [hm, he, he]

/-- Let $\sigma \colon S \otimes_R M \to A$ be an additive bijection onto a ring with
$\sigma(b \otimes a) = \alpha(b) m(a)$, and $L$ an additive map to a ring $G$ with
$L(b \otimes a) = f(b) g(a)$, where $m$ and $g$ are multiplicative for a product on $M$.  Then there
is a ring map $\psi \colon A \to G$ with $\psi \circ \alpha = f$ and $\psi \circ m = g$. -/
private theorem exists_ringHom_of_bijective_of_tmul_eq_mul {R S M A G : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [CommRing A] [CommRing G] (one : M)
    (mul : M → M → M) (σ : S ⊗[R] M →+ A) (hσ : Function.Bijective σ) (L : S ⊗[R] M →+ G)
    (α : S →+* A) (m : M → A) (hαm : ∀ b a, σ (b ⊗ₜ a) = α b * m a)
    (f : S →+* G) (g : M → G) (hfg : ∀ b a, L (b ⊗ₜ a) = f b * g a)
    (hm₁ : m one = 1) (hg₁ : g one = 1) (hm : ∀ a a', m (mul a a') = m a * m a')
    (hg : ∀ a a', g (mul a a') = g a * g a') :
    ∃ ψ : A →+* G, (∀ b, ψ (α b) = f b) ∧ ∀ a, ψ (m a) = g a := by
  obtain ⟨ψ, hψ⟩ := exists_ringHom_of_bijective_of_tmul one mul σ hσ L
    (by rw [hαm, hm₁, map_one, one_mul]) (by rw [hfg, hg₁, map_one, one_mul])
    (fun b b' a a' ↦ by rw [hαm, hαm, hαm, map_mul, hm, mul_mul_mul_comm])
    (fun b b' a a' ↦ by rw [hfg, hfg, hfg, map_mul, hg, mul_mul_mul_comm])
  exact ⟨ψ, fun b ↦ by rw [← mul_one (α b), ← hm₁, ← hαm, hψ, hfg, hg₁, mul_one],
    fun a ↦ by rw [← one_mul (m a), ← map_one α, ← hαm, hψ, hfg, map_one, one_mul]⟩

/-- Two ring maps out of $\mathcal O(U)$ and $\mathcal A(V)$ which agree on $\mathcal O(V)$ extend
to a ring map out of $\mathcal A(U)$. -/
theorem exists_chartLift (hA : A.IsQuasicoherent) {U V : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (κ : U ⟶ V) {G : Type u} [CommRing G]
    (f : (structureSheaf B S hS F hF).obj.obj (op U) →+* G) (g : A.right.obj.obj (op V) →+* G)
    (h : ∀ r, f (chartRestrict (hF := hF) κ r) = g (A.algebraMap (op V) r)) :
    ∃ ψ : A.right.obj.obj (op U) →+* G,
      (∀ b, ψ (A.algebraMap (op U) b) = f b) ∧ (∀ a, ψ (A.right.obj.map κ.op a) = g a) := by
  let := chartAlgebra (hF := hF) κ
  let f' : chartRing B S hS F hF U →+* G := f
  let : Algebra (chartRing B S hS F hF U) G := f'.toAlgebra
  let : Module (chartRing B S hS F hF V) G := Module.compHom G (f'.comp (chartRestrict κ))
  have : IsScalarTower (chartRing B S hS F hF V) (chartRing B S hS F hF U) G :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let g' : A.underlyingModule.val.obj (op V) →ₗ[chartRing B S hS F hF V] G :=
    { toFun a := g (modToRing A V a)
      map_add' a a' := map_add g (modToRing A V a) (modToRing A V a')
      map_smul' r a := by
        change g (A.algebraMap (op V) r * modToRing A V a) = f' (chartRestrict κ r) * g _
        rw [map_mul]
        exact congrArg (· * g (modToRing A V a)) (h r).symm }
  let L := LinearMap.liftBaseChange (chartRing B S hS F hF U) g'
  exact exists_ringHom_of_bijective_of_tmul_eq_mul (A := A.right.obj.obj (op U))
    (M := A.underlyingModule.val.obj (op V)) (1 : A.right.obj.obj (op V))
    (fun a a' ↦ (modToRing A V a * modToRing A V a' : A.right.obj.obj (op V)))
    (sectionsBaseChange A.underlyingModule κ).toAddMonoidHom
    (bijective_sectionsBaseChange_of_isQuasicoherent A hA hV hU κ) L.toAddMonoidHom
    (A.algebraMap (op U)) (fun a ↦ A.right.obj.map κ.op (modToRing A V a)) (fun _ _ ↦ rfl)
    f' (fun a ↦ g (modToRing A V a)) (fun _ _ ↦ rfl) (map_one (A.right.obj.map κ.op).hom)
    (map_one g) (fun _ _ ↦ map_mul (A.right.obj.map κ.op).hom _ _) (fun _ _ ↦ map_mul g _ _)

end AlgebraSheaf

end AlgebraicGeometry.Space
