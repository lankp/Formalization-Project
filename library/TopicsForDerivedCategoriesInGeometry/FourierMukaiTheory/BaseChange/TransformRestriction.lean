/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.IntegralTransformCube

/-!
# Restriction of an integral transform along morphisms to its source and target

Let $\Phi_E$ be the integral transform with kernel $E$ on $P$, for morphisms $p \colon P \to Y_1$
and $q \colon P \to Y_2$, and let $j_1 \colon C \to Y_1$ and $j_2 \colon D \to Y_2$ be morphisms.
Let $P_2$ be a fibre product of $P$ and $D$ over $Y_2$ and $P_3$ one of $P_2$ and $C$ over $Y_1$,
with the projection $h \colon P_3 \to P$. Flat base change for the two squares and the projection
formula give an isomorphism
$\mathbf{L}j_2^* \Phi_E(\mathbf{R}(j_1)_* A) \cong \Phi_{\mathbf{L}h^*E}(A)$, where the second
transform is that of $C \leftarrow P_3 \to D$.

The categories and functors are those of the abstract setting
`DCAG.BaseChange.FMCube.TensorPullPushData`, in which the base change maps and the
projection map are defined; their invertibility at the objects needed is a hypothesis.

## Main definitions

* `DCAG.BaseChange.FMCube.TensorPullPushData.restrictTransform`: the natural transformation
  $\mathbf{L}j_2^* \Phi_E(\mathbf{R}(j_1)_* A) \to \Phi_{\mathbf{L}h^*E}(A)$.

## Main results

* `DCAG.BaseChange.FMCube.TensorPullPushData.isIso_restrictTransform_app`: it is an
  isomorphism where the base change maps and the projection map are.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 6.10.

## Tags

integral transform, base change, projection formula
-/

@[expose] public section

namespace DCAG.BaseChange.FMCube.TensorPullPushData

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : TensorPullPushData.{v, u, v₁, u₁} S)
  {W W₂ W₃ Y₁ Y₂ C D : S} {p : W ⟶ Y₁} {q : W ⟶ Y₂} {j₁ : C ⟶ Y₁} {j₂ : D ⟶ Y₂} {a : W₂ ⟶ W}
  {q₂ : W₂ ⟶ D} {b : W₃ ⟶ W₂} {p₃ : W₃ ⟶ C}

/-- The natural transformation $\mathbf{L}j_2^* \Phi_E(\mathbf{R}(j_1)_* A) \to
\Phi_{\mathbf{L}(b ≫ a)^*E}(A)$ for the squares `q₂ ≫ j₂ = a ≫ q` and `b ≫ (a ≫ p) = p₃ ≫ j₁`: base
change for the first square, the monoidality of $\mathbf{L}a^*$, base change for the second square,
the projection formula for `b`, and the composition isomorphisms. -/
def restrictTransform (sq₂ : CommSq q₂ a j₂ q) (sq₁ : CommSq b p₃ (a ≫ p) j₁) (E : P.obj W) :
    P.push j₁ ⋙ P.transform p q E ⋙ P.pull j₂ ⟶
      P.transform p₃ (b ≫ q₂) ((P.pull (b ≫ a)).obj E) :=
  (whiskerLeft (P.push j₁ ⋙ P.pull p ⋙ P.tensorRight W E) (P.theta sq₂) :
      _ ⟶ (P.push j₁ ⋙ P.pull p) ⋙ (P.tensorRight W E ⋙ P.pull a) ⋙ P.push q₂) ≫
    (whiskerLeft (P.push j₁ ⋙ P.pull p) (whiskerRight (P.pullTensorRight a E).hom (P.push q₂)) :
      _ ⟶ P.push j₁ ⋙ (P.pull p ⋙ P.pull a) ⋙ P.tensorRight W₂ ((P.pull a).obj E) ⋙ P.push q₂) ≫
    (whiskerLeft (P.push j₁) (whiskerRight (P.pullComp a p).inv
        (P.tensorRight W₂ ((P.pull a).obj E) ⋙ P.push q₂)) :
      _ ⟶ (P.push j₁ ⋙ P.pull (a ≫ p)) ⋙ P.tensorRight W₂ ((P.pull a).obj E) ⋙ P.push q₂) ≫
    (whiskerRight (P.theta sq₁) (P.tensorRight W₂ ((P.pull a).obj E) ⋙ P.push q₂) :
      _ ⟶ P.pull p₃ ⋙ (P.push b ⋙ P.tensorRight W₂ ((P.pull a).obj E)) ⋙ P.push q₂) ≫
    (whiskerLeft (P.pull p₃) (whiskerRight (P.projMap b ((P.pull a).obj E)) (P.push q₂)) :
      _ ⟶ P.pull p₃ ⋙ P.tensorRight W₃ ((P.pull b).obj ((P.pull a).obj E)) ⋙
        P.push b ⋙ P.push q₂) ≫
    (whiskerLeft (P.pull p₃) (whiskerLeft _ (P.pushComp b q₂).inv) :
      _ ⟶ P.pull p₃ ⋙ P.tensorRight W₃ ((P.pull b).obj ((P.pull a).obj E)) ⋙ P.push (b ≫ q₂)) ≫
    whiskerLeft (P.pull p₃) (whiskerRight ((P.tensor W₃).flip.map ((P.pullComp b a).inv.app E))
      (P.push (b ≫ q₂)))

/-- The natural transformation `restrictTransform` is an isomorphism at `A` if the two base change
maps and the projection map are isomorphisms at the objects that `A` gives. -/
theorem isIso_restrictTransform_app (sq₂ : CommSq q₂ a j₂ q) (sq₁ : CommSq b p₃ (a ≫ p) j₁)
    (E : P.obj W) (A : P.obj C)
    (h₂ : IsIso ((P.theta sq₂).app
      ((P.tensorRight W E).obj ((P.pull p).obj ((P.push j₁).obj A)))))
    (h₁ : IsIso ((P.theta sq₁).app A))
    (h : IsIso ((P.projMap b ((P.pull a).obj E)).app ((P.pull p₃).obj A))) :
    IsIso ((P.restrictTransform sq₂ sq₁ E).app A) := by
  have h₂' : IsIso ((P.theta sq₂).app ((P.push j₁ ⋙ P.pull p ⋙ P.tensorRight W E).obj A)) := h₂
  simp only [restrictTransform, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  infer_instance

/-- Let `Q` be a property of the objects over `C` for which the two base change maps and the
projection map are isomorphisms at the objects that an object with `Q` gives.  Then
$\mathbf{L}j_2^* \Phi_E(\mathbf{R}(j_1)_* A) \cong \Phi_{\mathbf{L}(b ≫ a)^*E}(A)$, naturally in the
objects `A` with `Q`. -/
theorem nonempty_restrictTransform_iso (sq₂ : CommSq q₂ a j₂ q) (sq₁ : CommSq b p₃ (a ≫ p) j₁)
    (E : P.obj W) (Q : ObjectProperty (P.obj C))
    (h₂ : ∀ A, Q A → IsIso ((P.theta sq₂).app
      ((P.tensorRight W E).obj ((P.pull p).obj ((P.push j₁).obj A)))))
    (h₁ : ∀ A, Q A → IsIso ((P.theta sq₁).app A))
    (h : ∀ A, Q A → IsIso ((P.projMap b ((P.pull a).obj E)).app ((P.pull p₃).obj A))) :
    Nonempty (Q.ι ⋙ P.push j₁ ⋙ P.transform p q E ⋙ P.pull j₂ ≅
      Q.ι ⋙ P.transform p₃ (b ≫ q₂) ((P.pull (b ≫ a)).obj E)) := by
  have (A : Q.FullSubcategory) :
      IsIso ((whiskerLeft Q.ι (P.restrictTransform sq₂ sq₁ E)).app A) :=
    P.isIso_restrictTransform_app sq₂ sq₁ E A.obj (h₂ _ A.property) (h₁ _ A.property)
      (h _ A.property)
  have := NatIso.isIso_of_isIso_app (whiskerLeft Q.ι (P.restrictTransform sq₂ sq₁ E))
  exact ⟨asIso (whiskerLeft Q.ι (P.restrictTransform sq₂ sq₁ E))⟩

end DCAG.BaseChange.FMCube.TensorPullPushData
