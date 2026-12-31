/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/ConnectingHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the splittings are one structure
with the decomposition of the middle term as a field; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Cone
public import Preliminaries.DifferentialGradedAlgebra.Module.Admissible
public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex
public import Preliminaries.DifferentialGradedAlgebra.Module.Shift
public import Preliminaries.Tags.StacksAttribute

/-!
# The connecting homomorphism of an admissible short exact sequence

Let `0 → K → L → M → 0` be an admissible short exact sequence of right differential graded modules,
with maps `f` and `g`. Graded splittings `s : M → L` and `π : L → K` are compatible when
`f π + s g = 1`. Then `π d s` is a homomorphism of differential graded modules from `M` to `K[1]`,
the connecting homomorphism.

## Main definitions

* `DifferentialGradedModule.CompatibleSplittings f g`: the pairs of compatible graded splittings.
* `DifferentialGradedModule.connectingHom`: the connecting homomorphism.
* `DifferentialGradedModule.coneSplittings`: the splittings of the sequence
  `0 → L → C(f) → K[1] → 0`.

## Main results

* `DifferentialGradedModule.nonempty_compatibleSplittings`: an admissible short exact sequence has
  compatible splittings.

## References

* [Stacks Project, Tag 09JU](https://stacks.math.columbia.edu/tag/09JU)
* [Stacks Project, Tag 09K8](https://stacks.math.columbia.edu/tag/09K8)
-/

@[expose] public section

open CategoryTheory

universe u v w w₁ w₂ w₃

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
  {K : DifferentialGradedModule.{u, v, w₁} A} {L : DifferentialGradedModule.{u, v, w₂} A}
  {M : DifferentialGradedModule.{u, v, w₃} A}

/-- A graded section `s` of `g : L ⟶ M` and a graded retraction `π` of `f : K ⟶ L` with
`f π + s g = 1`. -/
structure CompatibleSplittings (f : Hom K L) (g : Hom L M) where
  /-- The graded section of `g`. -/
  s : GradedHom M L
  /-- The graded retraction of `f`. -/
  π : GradedHom L K
  /-- `s` is a section of `g`. -/
  g_s : ∀ x : M.M, g.toFun (s.toFun x) = x
  /-- `π` is a retraction of `f`. -/
  π_f : ∀ x : K.M, π.toFun (f.toFun x) = x
  /-- The middle term is the direct sum of the images of `f` and `s`. -/
  decomposition : ∀ y : L.M, f.toFun (π.toFun y) + s.toFun (g.toFun y) = y

namespace CompatibleSplittings

variable {f : Hom K L} {g : Hom L M} (c : CompatibleSplittings f g)

include c

/-- The composite `g f` is zero. -/
theorem g_f (x : K.M) : g.toFun (f.toFun x) = 0 := by
  have h := c.decomposition (f.toFun x)
  rw [c.π_f, add_eq_left] at h
  rw [← c.g_s (g.toFun (f.toFun x)), h, map_zero]

/-- The composite `π s` is zero. -/
theorem π_s (x : M.M) : c.π.toFun (c.s.toFun x) = 0 := by
  have h := c.decomposition (c.s.toFun x)
  rw [c.g_s, add_eq_right] at h
  rw [← c.π_f (c.π.toFun (c.s.toFun x)), h, map_zero]

/-- A sequence with compatible splittings is an admissible short exact sequence. -/
theorem isAdmissibleShortExact : IsAdmissibleShortExact f g where
  injective := Function.LeftInverse.injective c.π_f
  surjective := Function.RightInverse.surjective c.g_s
  exact := by
    refine le_antisymm (LinearMap.range_le_ker_iff.mpr (LinearMap.ext c.g_f)) fun y hy ↦
      ⟨c.π.toFun y, ?_⟩
    have h := c.decomposition y
    rwa [LinearMap.mem_ker.mp hy, map_zero, add_zero] at h
  admissibleMono := ⟨c.π, c.π_f⟩
  admissibleEpi := ⟨c.s, c.g_s⟩

end CompatibleSplittings

/-- An admissible short exact sequence has compatible splittings. -/
@[stacks 09K8 "part (1), compatible splittings"]
theorem nonempty_compatibleSplittings {f : Hom K L} {g : Hom L M}
    (hfg : IsAdmissibleShortExact f g) : Nonempty (CompatibleSplittings f g) := by
  obtain ⟨p, hp⟩ := hfg.admissibleMono
  obtain ⟨s, hs⟩ := hfg.admissibleEpi
  have hgf (x : K.M) : g.toFun (f.toFun x) = 0 :=
    LinearMap.mem_ker.mp (hfg.exact ▸ LinearMap.mem_range_self f.toFun x)
  let π : GradedHom L K :=
    { toFun := p.toFun - p.toFun ∘ₗ s.toFun ∘ₗ g.toFun
      map_smul := fun x a ↦ by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, p.map_smul, s.map_smul, g.map_smul,
          smul_sub]
      map_grading := fun n x hx ↦ sub_mem (p.map_grading n x hx)
        (p.map_grading n _ (s.map_grading n _ (g.map_grading n x hx))) }
  have hπ (y : L.M) : π.toFun y = p.toFun (y - s.toFun (g.toFun y)) := (map_sub _ _ _).symm
  refine ⟨⟨s, π, hs, fun x ↦ by rw [hπ, hgf, map_zero, sub_zero, hp], fun y ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ : y - s.toFun (g.toFun y) ∈ LinearMap.range f.toFun := by
    rw [hfg.exact, LinearMap.mem_ker, map_sub, hs, sub_self]
  rw [hπ, ← hz, hp, hz, sub_add_cancel]

variable {f : Hom K L} {g : Hom L M} (c : CompatibleSplittings f g)

/-- The formula `s (d x) = d (s x) - f (π (d (s x)))`. -/
theorem CompatibleSplittings.s_d (x : M.M) :
    c.s.toFun (M.d x) = L.d (c.s.toFun x) - f.toFun (c.π.toFun (L.d (c.s.toFun x))) := by
  have h := c.decomposition (L.d (c.s.toFun x))
  rw [g.toFun_d_apply, c.g_s] at h
  exact eq_sub_of_add_eq' h

/-- The formula `π (d y) = d (π y) + π (d (s (g y)))`. -/
theorem CompatibleSplittings.π_d (y : L.M) :
    c.π.toFun (L.d y) = K.d (c.π.toFun y) + c.π.toFun (L.d (c.s.toFun (g.toFun y))) := by
  conv_lhs => rw [← c.decomposition y, map_add, map_add, ← f.toFun_d_apply, c.π_f]

/-- The connecting homomorphism `x ↦ π (d (s x))` from `M` to `K[1]` of compatible splittings. -/
@[stacks 09JU "clause (i): δ = π ∘ d_L ∘ s is a morphism M ⟶ K[1] of differential graded A-modules"]
noncomputable def connectingHom : Hom M (shift K 1) where
  toFun := c.π.toFun ∘ₗ L.d ∘ₗ c.s.toFun
  map_smul x a := by
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | homogeneous x =>
      have h : c.π.toFun (MulOpposite.op (A.d a) • c.s.toFun (x : M.M)) = 0 := by
        rw [← c.s.map_smul, c.π_s]
      change c.π.toFun (L.d (c.s.toFun (MulOpposite.op a • (x : M.M)))) =
        MulOpposite.op a • c.π.toFun (L.d (c.s.toFun (x : M.M)))
      rw [c.s.map_smul, L.leibniz_apply _ _ (c.s.map_grading _ x x.2), map_add, c.π.map_smul,
        map_zsmul, h, smul_zero, add_zero]
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  map_grading n x hx := c.π.map_grading (n + 1) _ (L.d_mem n _ (c.s.map_grading n x hx))
  map_d := LinearMap.ext fun x ↦ by
    have hd : L.d (L.d (c.s.toFun x)) = 0 := LinearMap.congr_fun L.d_comp_d _
    change c.π.toFun (L.d (c.s.toFun (M.d x))) = (shift K 1).d (c.π.toFun (L.d (c.s.toFun x)))
    rw [c.s_d, map_sub, hd, zero_sub, map_neg, ← f.toFun_d_apply, c.π_f]
    simp [shift_d, Units.smul_def]

/-- The connecting homomorphism sends `x` to `π (d (s x))`. -/
@[simp] theorem connectingHom_toFun_apply (x : M.M) :
    (connectingHom c).toFun x = c.π.toFun (L.d (c.s.toFun x)) := rfl

/-- The splittings `(l, k) ↦ l` and `k ↦ (0, k)` of the sequence of a cone. -/
@[stacks 09KB "the admissible short exact sequence"]
noncomputable def coneSplittings {K L : DifferentialGradedModule.{u, v, w} A} (f : K ⟶ L) :
    CompatibleSplittings (coneInclusion f) (coneProjection f) where
  s :=
    { toFun := LinearMap.inr R L.M K.M
      map_smul := fun _ _ ↦ Prod.ext (smul_zero _).symm rfl
      map_grading := fun n _ hx ↦ (mem_coneGrading n _).mpr ⟨zero_mem _, hx⟩ }
  π :=
    { toFun := LinearMap.fst R L.M K.M
      map_smul := fun _ _ ↦ rfl
      map_grading := fun n x hx ↦ ((mem_coneGrading n x).mp hx).1 }
  g_s _ := rfl
  π_f _ := rfl
  decomposition _ := Prod.ext (add_zero _) (zero_add _)

/-- The connecting homomorphism of the sequence of the cone of `f` is `f[1]`. -/
@[stacks 09KB "the associated triangle"]
theorem connectingHom_coneSplittings {K L : DifferentialGradedModule.{u, v, w} A} (f : K ⟶ L) :
    connectingHom (coneSplittings f) = shiftMap f 1 :=
  Hom.ext (LinearMap.ext fun x ↦ (congrArg (· + f.toFun x) (map_zero L.d)).trans (zero_add _))

end DifferentialGradedModule
