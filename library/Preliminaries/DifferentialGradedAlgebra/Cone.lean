/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DGA/Cone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; rewritten without the structure of
cone data; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.Homotopy
public import Preliminaries.DifferentialGradedAlgebra.Module.Shift
public import Preliminaries.Tags.StacksAttribute

/-!
# The cone of a homomorphism of differential graded modules

The cone `C(f)` of a homomorphism `f : K ⟶ L` of right differential graded modules has the
underlying module `L × K`, the component `Lⁿ × Kⁿ⁺¹` in degree `n`, and the differential
`d (l, k) = (d l + f k, -d k)`.

## Main definitions

* `DifferentialGradedModule.coneModule f`: the cone, with `coneInclusion f : L ⟶ C(f)` and
  `coneProjection f : C(f) ⟶ K[1]`.
* `DifferentialGradedModule.coneDesc`: the homomorphism out of a cone given by a homotopy.
* `DifferentialGradedModule.coneMap`: the homomorphism of cones given by a square that commutes up
  to a homotopy.

## References

* [Stacks Project, Tag 09KA](https://stacks.math.columbia.edu/tag/09KA)
* [Stacks Project, Tag 09KD](https://stacks.math.columbia.edu/tag/09KD)
-/

@[expose] public section

open CategoryTheory DirectSum

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

section Grading

variable (K L : DifferentialGradedModule.{u, v, w} A)

/-- The grading of `L × K` whose component in degree `n` is `Lⁿ × Kⁿ⁺¹`. -/
def coneGrading (n : ℤ) : Submodule R (L.M × K.M) :=
  (L.grading n).prod (K.grading (n + 1))

variable {K L} in
/-- A pair is in degree `n` when its first entry is in degree `n` and its second in degree `n + 1`.
-/
theorem mem_coneGrading (n : ℤ) (x : L.M × K.M) :
    x ∈ coneGrading K L n ↔ x.1 ∈ L.grading n ∧ x.2 ∈ K.grading (n + 1) :=
  Submodule.mem_prod

/-- The inclusion of `Lⁿ` in degree `n` of `L × K`. -/
def coneGradingInl (n : ℤ) : L.grading n →ₗ[R] coneGrading K L n :=
  (LinearMap.inl R L.M K.M ∘ₗ (L.grading n).subtype).codRestrict _
    fun x ↦ (mem_coneGrading n _).mpr ⟨x.2, zero_mem _⟩

/-- The inclusion of `Kⁿ⁺¹` in degree `n` of `L × K`. -/
def coneGradingInr (n : ℤ) : (shift K 1).grading n →ₗ[R] coneGrading K L n :=
  (LinearMap.inr R L.M K.M ∘ₗ (K.grading (n + 1)).subtype).codRestrict _
    fun x ↦ (mem_coneGrading n _).mpr ⟨zero_mem _, x.2⟩

private lemma coeLinearMap_comp_lmap_coneGradingInl :
    DirectSum.coeLinearMap (coneGrading K L) ∘ₗ DirectSum.lmap (coneGradingInl K L) =
      LinearMap.inl R L.M K.M ∘ₗ DirectSum.coeLinearMap L.grading :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun y ↦ by
    exact (congrArg _ (DirectSum.lmap_lof ..)).trans ((DirectSum.coeLinearMap_lof ..).trans
      (congrArg (LinearMap.inl R L.M K.M) (DirectSum.coeLinearMap_lof L.grading n y)).symm)

private lemma coeLinearMap_comp_lmap_coneGradingInr :
    DirectSum.coeLinearMap (coneGrading K L) ∘ₗ DirectSum.lmap (coneGradingInr K L) =
      LinearMap.inr R L.M K.M ∘ₗ DirectSum.coeLinearMap (shift K 1).grading :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun y ↦ by
    exact (congrArg _ (DirectSum.lmap_lof ..)).trans ((DirectSum.coeLinearMap_lof ..).trans
      (congrArg (LinearMap.inr R L.M K.M)
        (DirectSum.coeLinearMap_lof (shift K 1).grading n y)).symm)

/-- The module `L × K` is the direct sum of the components `Lⁿ × Kⁿ⁺¹`. -/
@[instance_reducible] noncomputable def coneGradingDecomposition :
    DirectSum.Decomposition (coneGrading K L) :=
  .ofLinearMap _
    ((DirectSum.lmap (coneGradingInl K L) ∘ₗ (decomposeLinearEquiv L.grading).toLinearMap ∘ₗ
      LinearMap.fst R L.M K.M) +
      DirectSum.lmap (coneGradingInr K L) ∘ₗ
        (decomposeLinearEquiv (shift K 1).grading).toLinearMap ∘ₗ
        LinearMap.snd R L.M K.M)
    (by
      rw [LinearMap.comp_add]
      refine LinearMap.ext fun x ↦
        (congrArg₂ (· + ·) (LinearMap.congr_fun (coeLinearMap_comp_lmap_coneGradingInl K L) _)
          (LinearMap.congr_fun (coeLinearMap_comp_lmap_coneGradingInr K L) _)).trans <|
          Prod.ext ?_ ?_
      · exact (add_zero _).trans ((decompose L.grading).symm_apply_apply x.1)
      · exact (zero_add _).trans ((decompose (shift K 1).grading).symm_apply_apply x.2))
    (by
      refine DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
      obtain ⟨h₁, h₂⟩ := (mem_coneGrading n x).mp hx
      simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.coeLinearMap_lof,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_coe, decomposeLinearEquiv_apply,
        decompose_of_mem _ h₁, decompose_of_mem (shift K 1).grading (i := n) h₂,
        LinearMap.id_apply, ← DirectSum.lof_eq_of R, DirectSum.lmap_lof]
      refine (congrArg₂ (· + ·) rfl (DirectSum.lmap_lof _ _ _)).trans
        ((map_add _ _ _).symm.trans ?_)
      exact congrArg _ (Subtype.ext (Prod.ext (add_zero _) (zero_add _))))

end Grading

section Cone

variable {K L : DifferentialGradedModule.{u, v, w} A} (f : K ⟶ L)

/-- The differential `(l, k) ↦ (d l + f k, -d k)` of the cone of `f`. -/
def coneD : L.M × K.M →ₗ[R] L.M × K.M :=
  (L.d.coprod f.toFun).prod (-K.d ∘ₗ LinearMap.snd R L.M K.M)

/-- The differential of the cone of `f` sends `(l, k)` to `(d l + f k, -d k)`. -/
theorem coneD_apply (x : L.M × K.M) : coneD f x = (L.d x.1 + f.toFun x.2, -K.d x.2) := rfl

/-- The cone `C(f)` of a homomorphism `f : K ⟶ L`. -/
@[stacks 09KA, implicit_reducible]
noncomputable def coneModule : DifferentialGradedModule.{u, v, w} A where
  M := L.M × K.M
  grading := coneGrading K L
  decomposition := coneGradingDecomposition K L
  smul_mem n m x a hx ha := by
    rw [mem_coneGrading] at hx ⊢
    exact ⟨L.smul_mem n m x.1 a hx.1 ha, (shift K 1).smul_mem n m x.2 a hx.2 ha⟩
  d := coneD f
  d_comp_d := by
    refine LinearMap.ext fun x ↦ ?_
    have hL := LinearMap.congr_fun L.d_comp_d x.1
    have hK := LinearMap.congr_fun K.d_comp_d x.2
    have hf := LinearMap.congr_fun f.map_d x.2
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hL hK hf
    simp [coneD_apply, map_add, hL, hK, hf]
  d_mem n x hx := by
    rw [mem_coneGrading] at hx ⊢
    exact ⟨add_mem (L.d_mem n x.1 hx.1) (f.map_grading (n + 1) x.2 hx.2),
      neg_mem (K.d_mem (n + 1) x.2 hx.2)⟩
  leibniz n m x a hx ha := by
    obtain ⟨h₁, h₂⟩ := (mem_coneGrading n x).mp hx
    have hK := (shift K 1).leibniz n m x.2 a h₂ ha
    refine Prod.ext ?_ (by simpa [coneD_apply] using hK)
    simp only [coneD_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add]
    rw [L.leibniz n m x.1 a h₁ ha, f.map_smul, smul_add]
    abel

/-- The inclusion `l ↦ (l, 0)` of `L` in the cone of `f : K ⟶ L`. -/
@[stacks 09KA "the inclusion"]
def coneInclusion : L ⟶ coneModule f where
  toFun := LinearMap.inl R L.M K.M
  map_smul x a := Prod.ext rfl (smul_zero _).symm
  map_grading n x hx := (mem_coneGrading n _).mpr ⟨hx, zero_mem _⟩
  map_d := LinearMap.ext fun x ↦ by
    refine Prod.ext ?_ ?_
    · exact (add_zero (L.d x)).symm.trans (congrArg (L.d x + ·) (map_zero f.toFun).symm)
    · exact (neg_zero.symm.trans (congrArg Neg.neg (map_zero K.d).symm))

/-- The projection `(l, k) ↦ k` of the cone of `f : K ⟶ L` to `K[1]`. -/
@[stacks 09KA "the projection"]
def coneProjection : coneModule f ⟶ shift K 1 where
  toFun := LinearMap.snd R L.M K.M
  map_smul _ _ := rfl
  map_grading n x hx := ((mem_coneGrading n x).mp hx).2
  map_d := LinearMap.ext fun x ↦ by
    change -K.d x.2 = (shift K 1).d x.2
    simp [shift_d, Units.smul_def]

/-- The inclusion in the cone sends `l` to `(l, 0)`. -/
@[simp] theorem coneInclusion_toFun_apply (l : L.M) : (coneInclusion f).toFun l = (l, (0 : K.M)) :=
  rfl

/-- The projection of the cone sends `(l, k)` to `k`. -/
@[simp] theorem coneProjection_toFun_apply (x : L.M × K.M) : (coneProjection f).toFun x = x.2 := rfl

/-- The inclusion in the cone followed by the projection is zero. -/
@[reassoc (attr := simp)]
theorem coneInclusion_coneProjection : coneInclusion f ≫ coneProjection f = 0 :=
  Hom.ext (LinearMap.ext fun _ ↦ rfl)

end Cone

section Desc

variable {K L M : DifferentialGradedModule.{u, v, w} A}

/-- The homomorphism `(l, k) ↦ g l + h k` out of the cone of `f : K ⟶ L`, for a homomorphism
`g : L ⟶ M` and a homotopy `h` from `f ≫ g` to zero. -/
def coneDesc (f : K ⟶ L) (g : L ⟶ M) (H : Homotopy (f ≫ g) 0) : coneModule f ⟶ M where
  toFun := g.toFun.coprod (H.toLinearMap.restrictScalars R)
  map_smul x a := by
    change g.toFun (MulOpposite.op a • x.1) + H.toLinearMap (MulOpposite.op a • x.2) =
      MulOpposite.op a • (g.toFun x.1 + H.toLinearMap x.2)
    rw [g.map_smul, H.toLinearMap.map_smul, smul_add]
  map_grading n x hx := by
    obtain ⟨hx₁, hx₂⟩ := (mem_coneGrading n x).mp hx
    have hH := H.map_grading (n + 1) x.2 hx₂
    rw [add_sub_cancel_right] at hH
    exact add_mem (g.map_grading n x.1 hx₁) hH
  map_d := by
    refine LinearMap.ext fun x ↦ ?_
    have hg := LinearMap.congr_fun g.map_d x.1
    have hH := H.homotopy_eq x.2
    rw [Hom.comp_toFun_apply, Hom.hom_zero_toFun] at hH
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, sub_zero] at hg hH
    change g.toFun (L.d x.1 + f.toFun x.2) + H.toLinearMap (-K.d x.2) =
      M.d (g.toFun x.1 + H.toLinearMap x.2)
    rw [map_add, map_add, map_neg, hg, hH]
    abel

/-- The homomorphism out of the cone given by `g` and `h` sends `(l, k)` to `g l + h k`. -/
@[simp] theorem coneDesc_toFun_apply (f : K ⟶ L) (g : L ⟶ M) (H : Homotopy (f ≫ g) 0)
    (x : L.M × K.M) :
    (coneDesc f g H).toFun x = g.toFun x.1 + H.toLinearMap x.2 := rfl

/-- The inclusion in the cone followed by the homomorphism given by `g` and `h` is `g`. -/
@[reassoc (attr := simp)]
theorem coneInclusion_coneDesc (f : K ⟶ L) (g : L ⟶ M) (H : Homotopy (f ≫ g) 0) :
    coneInclusion f ≫ coneDesc f g H = g :=
  Hom.ext (LinearMap.ext fun x ↦ (congrArg (g.toFun x + ·) (map_zero H.toLinearMap)).trans
    (add_zero _))

end Desc

section Map

variable {K₁ L₁ K₂ L₂ : DifferentialGradedModule.{u, v, w} A}
  {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}

/-- The homomorphism `(l, k) ↦ (b l + h k, a k)` of cones, for a square that commutes up to the
homotopy `h`. -/
@[stacks 09KD]
def coneMap (H : Homotopy (f₁ ≫ b) (a ≫ f₂)) : coneModule f₁ ⟶ coneModule f₂ where
  toFun := (b.toFun.coprod (H.toLinearMap.restrictScalars R)).prod
    (a.toFun ∘ₗ LinearMap.snd R L₁.M K₁.M)
  map_smul x c := by
    refine Prod.ext ?_ (a.map_smul x.2 c)
    change b.toFun (MulOpposite.op c • x.1) + H.toLinearMap (MulOpposite.op c • x.2) =
      MulOpposite.op c • (b.toFun x.1 + H.toLinearMap x.2)
    rw [b.map_smul, H.toLinearMap.map_smul, smul_add]
  map_grading n x hx := by
    obtain ⟨hx₁, hx₂⟩ := (mem_coneGrading n x).mp hx
    have hH := H.map_grading (n + 1) x.2 hx₂
    rw [add_sub_cancel_right] at hH
    exact (mem_coneGrading n _).mpr ⟨add_mem (b.map_grading n x.1 hx₁) hH, a.map_grading (n + 1) x.2
      hx₂⟩
  map_d := by
    refine LinearMap.ext fun x ↦ ?_
    have hb := LinearMap.congr_fun b.map_d x.1
    have ha := LinearMap.congr_fun a.map_d x.2
    have hH := H.homotopy_eq x.2
    rw [Hom.comp_toFun_apply, Hom.comp_toFun_apply, sub_eq_iff_eq_add] at hH
    simp only [LinearMap.comp_apply] at hb ha
    refine Prod.ext ?_ ((map_neg a.toFun _).trans (congrArg Neg.neg ha))
    change b.toFun (L₁.d x.1 + f₁.toFun x.2) + H.toLinearMap (-K₁.d x.2) =
      L₂.d (b.toFun x.1 + H.toLinearMap x.2) + f₂.toFun (a.toFun x.2)
    rw [map_add, map_add, map_neg, hb, hH]
    abel

/-- The homomorphism of cones given by `a`, `b` and `h` sends `(l, k)` to `(b l + h k, a k)`. -/
@[simp] theorem coneMap_toFun_apply (H : Homotopy (f₁ ≫ b) (a ≫ f₂)) (x : L₁.M × K₁.M) :
    (coneMap H).toFun x = (b.toFun x.1 + H.toLinearMap x.2, a.toFun x.2) := rfl

/-- The homomorphism of cones is compatible with the inclusions. -/
@[reassoc]
theorem coneInclusion_coneMap (H : Homotopy (f₁ ≫ b) (a ≫ f₂)) :
    coneInclusion f₁ ≫ coneMap H = b ≫ coneInclusion f₂ :=
  Hom.ext (LinearMap.ext fun x ↦ Prod.ext
    ((congrArg (b.toFun x + ·) (map_zero H.toLinearMap)).trans (add_zero _)) (map_zero a.toFun))

/-- The homomorphism of cones is compatible with the projections. -/
@[reassoc]
theorem coneMap_coneProjection (H : Homotopy (f₁ ≫ b) (a ≫ f₂)) :
    coneMap H ≫ coneProjection f₂ = coneProjection f₁ ≫ shiftMap a 1 :=
  Hom.ext (LinearMap.ext fun _ ↦ rfl)

end Map

end DifferentialGradedModule
