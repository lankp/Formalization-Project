/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjInvertibleLocus/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Restriction
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Trivialization
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.InvertibleLocus
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Tensor

/-!
# The locus on `Proj S` where the `d`-divisible twists are invertible

Let `S` be a graded ring, `X = Proj(S)` and `d ≥ 1`. The open `W_d` of `X` is the largest one on
which every `𝒪_X(dn)` is invertible and every multiplication map `𝒪_X(nd) ⊗ 𝒪_X(md) → 𝒪_X(nd + md)`
is an isomorphism ([Stacks, Tag 01MU]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap`: The canonical multiplication
  map `𝒪(a) ⊗ 𝒪(b) → 𝒪(a+b)` on `Proj S`: the associated-sheaf tensor map followed by the sheaf map
  induced by multiplication `S(a) ⊗ S(b) → S(a+b)`.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.IsGoodOpen`: An open on which the twists `𝒪(dn)` are
  invertible and the multiplication maps between them are isomorphisms ([Stacks, Tag 01MU]).
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.whereInvertible`: The largest open `W_d` on which the
  twists `𝒪(dn)` are invertible and the multiplication maps between them are isomorphisms ([Stacks,
  Tag 01MU]).

## Main results

* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.le_whereInvertible_of_isGoodOpen`: A good open lies in
  the invertible locus.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.iSup_basicOpen_mul_eq_ratioLocus`: The union of the
  `D₊(fg)` with `deg f = deg g + d` is `ratioLocus`.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_pullback_twistingSheaf_basicOpen_mul`:
  For `p` homogeneous of degree `e + d` and `q` homogeneous of degree `e`, every twist `𝒪(dn)` is
  invertible on the standard open `D₊(pq)`.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.isGoodOpen_basicOpen_mul_of_isIso_mul` and
  `DCAG.AlgebraicGeometry.ProjInvertibleLocus.ratioLocus_le_whereInvertible_of_isIso_mul`: `⋃ D₊(fg)
  ⊆ W_d` if the multiplication maps are isomorphisms on the `D₊(pq)`.

## References

* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjSheafFunctoriality
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.ProjInvertibleLocus

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The action of `ℕ` on `ℤ` by addition, which lets a nonnegatively graded ring act on an
integer-graded module. -/
local instance instVAddNatInt : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

/-! ### The multiplication maps between twists -/

/-- Multiplication maps the graded tensor product of two twists of the regular module into the twist
by the sum of the indices. -/
theorem twistMultiplication_preserves_grading (a b i : ℤ) (z : S ⊗[S] S)
    (hz : z ∈ DCAG.GradedModule.tensorGrading
      (twistGrading (S := S) 𝒮 a) (twistGrading (S := S) 𝒮 b) i) :
    (TensorProduct.lid S S).toLinearMap z ∈ twistGrading (S := S) 𝒮 (a + b) i :=
  DCAG.GradedModule.lid_mem_twistGrading 𝒮 a b i z hz

/-- The canonical multiplication map `𝒪(a) ⊗ 𝒪(b) → 𝒪(a+b)` on `Proj S`: the associated-sheaf
tensor map followed by the sheaf map induced by multiplication `S(a) ⊗ S(b) → S(a+b)`. -/
noncomputable def twistMultiplicationMap (a b : ℤ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(((AlgebraicGeometry.Proj
      𝒮).toRingedSpace)).presheaf, (((AlgebraicGeometry.Proj
      𝒮).toRingedSpace)).IsSheaf⟩).obj ((twistingSheaf 𝒮 a))).obj ((twistingSheaf 𝒮 b))) ⟶
        twistingSheaf 𝒮 (a + b) := by
  letI := tensorGradingDecomposition (S := S) 𝒮
    (twistGrading (S := S) 𝒮 a) (twistGrading (S := S) 𝒮 b)
  letI := tensorGrading_gradedSMul (S := S) 𝒮
    (twistGrading (S := S) 𝒮 a) (twistGrading (S := S) 𝒮 b)
  exact associatedModuleSheafTensorMap 𝒮
      (twistGrading (S := S) 𝒮 a) (twistGrading (S := S) 𝒮 b) ≫
    associatedModuleSheafMap 𝒮
      (DCAG.GradedModule.tensorGrading
        (twistGrading (S := S) 𝒮 a) (twistGrading (S := S) 𝒮 b))
      (twistGrading (S := S) 𝒮 (a + b))
      (TensorProduct.lid S S).toLinearMap
      (twistMultiplication_preserves_grading 𝒮 a b)

add_to_stacks 01MO twistMultiplicationMap

/-! ### The goodness condition and the invertible locus -/

/-- An open on which the twists `𝒪(dn)` are invertible and the multiplication maps between them are
isomorphisms ([Stacks, Tag 01MU]). -/
def IsGoodOpen (d : ℕ) (U : (AlgebraicGeometry.Proj 𝒮).Opens) : Prop :=
  (∀ n : ℤ,
    SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback U.ι).obj (twistingSheaf 𝒮 ((d : ℤ) * n)))) ∧
  (∀ n m : ℤ,
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      (twistMultiplicationMap 𝒮 ((d : ℤ) * n) ((d : ℤ) * m))))

/-- The largest open `W_d` on which the twists `𝒪(dn)` are invertible and the multiplication maps
between them are isomorphisms ([Stacks, Tag 01MU]). -/
def whereInvertible (d : ℕ) : (AlgebraicGeometry.Proj 𝒮).Opens :=
  sSup {U | IsGoodOpen 𝒮 d U}

/-- A good open lies in the invertible locus. -/
theorem le_whereInvertible_of_isGoodOpen {d : ℕ} {U : (AlgebraicGeometry.Proj 𝒮).Opens}
    (hU : IsGoodOpen 𝒮 d U) : U ≤ whereInvertible 𝒮 d :=
  le_sSup hU

/-- The union of the `D₊(fg)` with `deg f = deg g + d` is `ratioLocus`. -/
theorem iSup_basicOpen_mul_eq_ratioLocus (d : ℕ) :
    (⨆ (e : ℕ) (f : 𝒮 (e + d)) (g : 𝒮 e),
      AlgebraicGeometry.Proj.basicOpen 𝒮 ((f : S) * (g : S))) = ProjShared.ratioLocus 𝒮 d :=
  rfl

/-! ### The invertibility half of goodness of `D₊(pq)` -/

variable {p q : S} {e d : ℕ}

/-- For `p` homogeneous of degree `e + d` and `q` homogeneous of degree `e`, every twist `𝒪(dn)` is
invertible on the standard open `D₊(pq)`. -/
theorem isInvertible_pullback_twistingSheaf_basicOpen_mul (hp : p ∈ 𝒮 (e + d)) (hq : q ∈ 𝒮 e)
    (n : ℤ) :
    SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q)).toScheme.presheaf
      (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q)).toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q)).ι).obj
        (twistingSheaf 𝒮 ((d : ℤ) * n))) :=
  isInvertible_pullback_of_iso_unit _ _
    (ratioOverIsoUnit 𝒮 hp hq (mul_comm (n : ℤ) (d : ℤ)))

/-- `D₊(pq)` is a good open if the multiplication maps between the twists `𝒪(dn)` are isomorphisms
on it. -/
theorem isGoodOpen_basicOpen_mul_of_isIso_mul (hp : p ∈ 𝒮 (e + d)) (hq : q ∈ 𝒮 e)
    (hmul : ∀ n m : ℤ, IsIso ((twistMultiplicationMap 𝒮 ((d : ℤ) * n) ((d : ℤ) * m)).over
      (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q)))) :
    IsGoodOpen 𝒮 d (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q)) :=
  ⟨isInvertible_pullback_twistingSheaf_basicOpen_mul 𝒮 hp hq,
    fun n m ↦ isIso_restrictFunctor_map_of_isIso_over _ _ (hmul n m)⟩

/-- `⋃ D₊(fg) ⊆ W_d` if the multiplication maps between the twists `𝒪(dn)` are isomorphisms on every
`D₊(pq)`. -/
theorem ratioLocus_le_whereInvertible_of_isIso_mul (d : ℕ)
    (hmul : ∀ (e : ℕ) (f : 𝒮 (e + d)) (g : 𝒮 e) (n m : ℤ),
      IsIso ((twistMultiplicationMap 𝒮 ((d : ℤ) * n) ((d : ℤ) * m)).over
        (AlgebraicGeometry.Proj.basicOpen 𝒮 ((f : S) * (g : S))))) :
    ProjShared.ratioLocus 𝒮 d ≤ whereInvertible 𝒮 d := by
  rw [← iSup_basicOpen_mul_eq_ratioLocus 𝒮 d]
  refine iSup_le fun e ↦ iSup_le fun f ↦ iSup_le fun g ↦ ?_
  exact le_whereInvertible_of_isGoodOpen 𝒮
    (isGoodOpen_basicOpen_mul_of_isIso_mul 𝒮 f.2 g.2 (hmul e f g))

end DCAG.AlgebraicGeometry.ProjInvertibleLocus
