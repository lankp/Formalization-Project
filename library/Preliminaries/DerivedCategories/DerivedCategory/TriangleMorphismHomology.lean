/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TriangleMorphismHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# The cohomology of a distinguished triangle

If the third object of a distinguished triangle has no cohomology in the degrees `n - 1` and `n`,
then the first map is an isomorphism on `Hⁿ`; if the first object has none in the degrees `n` and
`n + 1`, then the second map is.

## Main results

* `CategoryTheory.Functor.isIso_shift_map_mor₁`, `CategoryTheory.Functor.isIso_shift_map_mor₂`:
  these statements for a homological functor.
* `DerivedCategory.isIso_homologyMap_mor₁`, `DerivedCategory.isIso_homologyMap_mor₂`: the same for
  the cohomology of a derived category.
* `CategoryTheory.NatTrans.isIso_map_app_iff`: a natural transformation, read on `Hⁿ`, is an
  isomorphism at the source of a morphism exactly when it is at the target, if both functors carry
  the morphism to an isomorphism on `Hⁿ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

/-- Let `η : F ⟶ G` be a natural transformation, `H` a functor and `g : X ⟶ Y` a morphism with
`H(F(g))` and `H(G(g))` isomorphisms.  Then `H(η_X)` is an isomorphism exactly when `H(η_Y)` is. -/
theorem NatTrans.isIso_map_app_iff {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} (η : F ⟶ G) (H : D ⥤ E) {X Y : C} (g : X ⟶ Y) (h₁ : IsIso (H.map (F.map g)))
    (h₂ : IsIso (H.map (G.map g))) : IsIso (H.map (η.app X)) ↔ IsIso (H.map (η.app Y)) := by
  have h : H.map (F.map g) ≫ H.map (η.app Y) = H.map (η.app X) ≫ H.map (G.map g) := by
    rw [← H.map_comp, η.naturality, H.map_comp]
  exact ⟨fun _ ↦ .of_isIso_fac_left h, fun _ ↦ .of_isIso_fac_right h.symm⟩

namespace Functor

variable {D A : Type*} [Category* D] [Category* A] [Abelian A] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : D ⥤ A)
  [F.IsHomological] [F.ShiftSequence ℤ] (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)

include hT

/-- Let `F` be a homological functor with `Fⁿ` and `Fⁿ⁻¹` zero at the third object of a
distinguished triangle.  Then `Fⁿ` carries the first map to an isomorphism. -/
theorem isIso_shift_map_mor₁ (h : IsZero ((F.shift n).obj T.obj₃))
    (h' : IsZero ((F.shift (n - 1)).obj T.obj₃)) : IsIso ((F.shift n).map T.mor₁) :=
  have := (F.homologySequence_epi_shift_map_mor₁_iff T hT n).2 (h.eq_of_tgt _ _)
  have := (F.homologySequence_mono_shift_map_mor₁_iff T hT (n - 1) n (by lia)).2
    (h'.eq_of_src _ _)
  isIso_of_mono_of_epi _

/-- Let `F` be a homological functor with `Fⁿ` and `Fⁿ⁺¹` zero at the first object of a
distinguished triangle.  Then `Fⁿ` carries the second map to an isomorphism. -/
theorem isIso_shift_map_mor₂ (h : IsZero ((F.shift n).obj T.obj₁))
    (h' : IsZero ((F.shift (n + 1)).obj T.obj₁)) : IsIso ((F.shift n).map T.mor₂) :=
  have := (F.homologySequence_mono_shift_map_mor₂_iff T hT n).2 (h.eq_of_src _ _)
  have := (F.homologySequence_epi_shift_map_mor₂_iff T hT n (n + 1) rfl).2 (h'.eq_of_tgt _ _)
  isIso_of_mono_of_epi _

end Functor

end CategoryTheory

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

open HomologySequence

section

variable (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang (DerivedCategory C)) (n : ℤ)

include hT

/-- In a distinguished triangle, the first map is an isomorphism on `Hⁿ` if the third object has no
cohomology in the degrees `n` and `n - 1`. -/
theorem isIso_homologyMap_mor₁ (h : IsZero ((homologyFunctor C n).obj T.obj₃))
    (h' : IsZero ((homologyFunctor C (n - 1)).obj T.obj₃)) :
    IsIso ((homologyFunctor C n).map T.mor₁) :=
  (homologyFunctor C 0).isIso_shift_map_mor₁ T hT n h h'

/-- In a distinguished triangle, the second map is an isomorphism on `Hⁿ` if the first object has no
cohomology in the degrees `n` and `n + 1`. -/
theorem isIso_homologyMap_mor₂ (h : IsZero ((homologyFunctor C n).obj T.obj₁))
    (h' : IsZero ((homologyFunctor C (n + 1)).obj T.obj₁)) :
    IsIso ((homologyFunctor C n).map T.mor₂) :=
  (homologyFunctor C 0).isIso_shift_map_mor₂ T hT n h h'

/-- In a distinguished triangle with third object in `D^{≥ m}`, the first map is an isomorphism on
`Hⁿ` for `n < m`. -/
theorem isIso_homologyMap_mor₁_of_isGE₃ (m : ℤ) (h : T.obj₃.IsGE m) (hn : n < m) :
    IsIso ((homologyFunctor C n).map T.mor₁) :=
  isIso_homologyMap_mor₁ T hT n (T.obj₃.isZero_of_isGE m n hn)
    (T.obj₃.isZero_of_isGE m (n - 1) (by lia))

/-- In a distinguished triangle with first object in `D^{≤ m}`, the second map is an isomorphism on
`Hⁿ` for `m < n`. -/
theorem isIso_homologyMap_mor₂_of_isLE₁ (m : ℤ) (h : T.obj₁.IsLE m) (hn : m < n) :
    IsIso ((homologyFunctor C n).map T.mor₂) :=
  isIso_homologyMap_mor₂ T hT n (T.obj₁.isZero_of_isLE m n hn)
    (T.obj₁.isZero_of_isLE m (n + 1) (by lia))

end

variable {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)

include hT

/-- In a distinguished triangle, the third object has no cohomology in degree `n` if the first map
is an epimorphism on `Hⁿ` and a monomorphism on `Hⁿ⁺¹`. -/
theorem isZero_homologyFunctor_obj₃ (n : ℤ) (h₁ : Epi ((homologyFunctor C n).map T.mor₁))
    (h₂ : Mono ((homologyFunctor C (n + 1)).map T.mor₁)) :
    IsZero ((homologyFunctor C n).obj T.obj₃) :=
  (exact₃ T hT n (n + 1) rfl).isZero_X₂ ((epi_homologyMap_mor₁_iff T hT n).1 h₁)
    ((mono_homologyMap_mor₁_iff T hT n (n + 1) rfl).1 h₂)

end DerivedCategory
