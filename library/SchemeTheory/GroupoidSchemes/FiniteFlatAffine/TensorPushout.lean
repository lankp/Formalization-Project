/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/TensorPushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Changing the two factors of a tensor product is a pushout square

For `R`-algebra maps `s : A → B` and `p : D → E`, the square

```
A ⊗[R] D ⟶ B ⊗[R] D
    ↓           ↓
A ⊗[R] E ⟶ B ⊗[R] E
```

is cocartesian.

## Main results

* `Algebra.TensorProduct.isPushout_map`: the square is a pushout of commutative rings.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace Algebra.TensorProduct

variable {R A B D E : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing D] [CommRing E]
variable [Algebra R A] [Algebra R B] [Algebra R D] [Algebra R E]

/-- Changing the right factor and then the left factor changes both at once. -/
theorem map_id_comp_map (s : A →ₐ[R] B) (p : D →ₐ[R] E) :
    (map s (AlgHom.id R E)).comp (map (AlgHom.id R A) p) = map s p := by
  ext <;> simp

/-- Changing the left factor and then the right factor changes both at once. -/
theorem map_comp_map_id (s : A →ₐ[R] B) (p : D →ₐ[R] E) :
    (map (AlgHom.id R B) p).comp (map s (AlgHom.id R D)) = map s p := by
  ext <;> simp

/-- Changing the left and the right factor of a tensor product commute. -/
theorem map_id_comp_map_eq_map_comp_map_id (s : A →ₐ[R] B) (p : D →ₐ[R] E) :
    (map s (AlgHom.id R E)).comp (map (AlgHom.id R A) p) =
      (map (AlgHom.id R B) p).comp (map s (AlgHom.id R D)) :=
  (map_id_comp_map s p).trans (map_comp_map_id s p).symm

/-- The algebra `B ⊗[R] D` is the pushout of `A ⊗[R] D` along `A → B`. -/
private theorem isPushout_includeLeft (D : Type u) [CommRing D] [Algebra R D] (s : A →ₐ[R] B) :
    CategoryTheory.IsPushout (CommRingCat.ofHom s.toRingHom)
      (CommRingCat.ofHom (includeLeftRingHom : A →+* A ⊗[R] D))
      (CommRingCat.ofHom (includeLeftRingHom : B →+* B ⊗[R] D))
      (CommRingCat.ofHom (map s (AlgHom.id R D)).toRingHom) := by
  have h₁ : CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom s.toRingHom =
      CommRingCat.ofHom (algebraMap R B) := CommRingCat.hom_ext s.comp_algebraMap
  have h₂ : CommRingCat.ofHom (includeRight : D →ₐ[R] A ⊗[R] D).toRingHom ≫
      CommRingCat.ofHom (map s (AlgHom.id R D)).toRingHom =
        CommRingCat.ofHom (includeRight : D →ₐ[R] B ⊗[R] D).toRingHom := by
    ext; simp
  refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (algebraMap R A)) ?_ (by ext; simp)
    (CommRingCat.isPushout_tensorProduct R A D)
  rw [h₁, h₂]
  exact CommRingCat.isPushout_tensorProduct R B D

/-- Changing the two factors of a tensor product separately is a cocartesian square of
commutative rings. -/
theorem isPushout_map (s : A →ₐ[R] B) (p : D →ₐ[R] E) :
    CategoryTheory.IsPushout
      (CommRingCat.ofHom (map s (AlgHom.id R D)).toRingHom)
      (CommRingCat.ofHom (map (AlgHom.id R A) p).toRingHom)
      (CommRingCat.ofHom (map (AlgHom.id R B) p).toRingHom)
      (CommRingCat.ofHom (map s (AlgHom.id R E)).toRingHom) := by
  have h (A : Type u) [CommRing A] [Algebra R A] :
      CommRingCat.ofHom (includeLeftRingHom : A →+* A ⊗[R] D) ≫
        CommRingCat.ofHom (map (AlgHom.id R A) p).toRingHom =
          CommRingCat.ofHom (includeLeftRingHom : A →+* A ⊗[R] E) := by
    ext; simp
  refine IsPushout.of_top (h₁₁ := CommRingCat.ofHom s.toRingHom) ?_ ?_
    (isPushout_includeLeft D s)
  · rw [h, h]
    exact isPushout_includeLeft E s
  · exact CommRingCat.hom_ext
      (congrArg AlgHom.toRingHom (map_id_comp_map_eq_map_comp_map_id s p)).symm

end Algebra.TensorProduct

end
