/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/Projective/Determinant/ShortExact/Construction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.ProdDeterminant
public import Preliminaries.Tags.StacksAttribute
import all Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.ProdDeterminant

/-!
# Determinants of short exact sequences of finite projective modules

Let `R` be a commutative ring. A short exact sequence `0 → M' → M → M'' → 0` of finite
projective `R`-modules induces a canonical isomorphism
`det M' ⊗ det M'' ≅ det M` of determinant lines. This isomorphism is natural in the sequence:
an isomorphism of short exact sequences carries one isomorphism to the other.

## Main definitions

* `ProjectiveDeterminant.determinantTensorDeterminantEquivOfExact`: the isomorphism
  `det M' ⊗ det M'' ≅ det M` attached to a short exact sequence.

## References

* [Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
* [Stacks Project, Tag 0FJC](https://stacks.math.columbia.edu/tag/0FJC)
-/

namespace ProjectiveDeterminant

section

universe u v w x

open DirectSum
open scoped TensorProduct

/-- Functoriality of `ExteriorAlgebra.map`, stated pointwise. -/
private theorem exteriorMap_map_apply
    {R V W X : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup X] [Module R X] (f : V →ₗ[R] W) (g : W →ₗ[R] X)
    (z : ExteriorAlgebra R V) :
    ExteriorAlgebra.map g (ExteriorAlgebra.map f z) =
      ExteriorAlgebra.map (g.comp f) z := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

private theorem determinantSubmoduleProdEquiv_tmul
    {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.Projective R B]
    (a : determinantSubmodule (R := R) (M := A))
    (b : determinantSubmodule (R := R) (M := B)) :
    ((determinantSubmoduleProdEquiv (R := R) (A := A) (B := B)).1
        (a ⊗ₜ[R] b)).1 =
      ExteriorAlgebra.map (LinearMap.inl R A B) (a : ExteriorAlgebra R A) *
        ExteriorAlgebra.map (LinearMap.inr R A B) (b : ExteriorAlgebra R B) :=
  (determinantSubmoduleProdEquiv (R := R) (A := A) (B := B)).2 a b

private theorem exactEquivProd_map_f
    {R : Type u} [CommRing R]
    {M' : Type v} {M : Type w} {M'' : Type x}
    [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M''] [Module.Projective R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (a : M') :
    exactEquivProd f g hf hfg hg (f a) = (a, 0) :=
  (exactEquivProdData f g hf hfg hg).2.1 a

private theorem exactEquivProd_snd
    {R : Type u} [CommRing R]
    {M' : Type v} {M : Type w} {M'' : Type x}
    [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M''] [Module.Projective R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (m : M) :
    (exactEquivProd f g hf hfg hg m).2 = g m :=
  (exactEquivProdData f g hf hfg hg).2.2 m

/-- An element killed by the first factor multiplies any element as its image in the second factor.
-/
private theorem mul_eq_mul_map_snd_of_ι_mul_eq_zero {R A B : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] {y : ExteriorAlgebra R (A × B)} :
    ∀ z : ExteriorAlgebra R (A × B), (∀ a : A, ExteriorAlgebra.ι R (a, (0 : B)) * z = 0) →
      z * y = z * ExteriorAlgebra.map ((LinearMap.inr R A B).comp (LinearMap.snd R A B)) y := by
  let j : ExteriorAlgebra R (A × B) →ₐ[R] ExteriorAlgebra R (A × B) := ExteriorAlgebra.map
    ((LinearMap.inr R A B).comp (LinearMap.snd R A B))
  induction y using ExteriorAlgebra.induction with
  | algebraMap r =>
      intro z hz
      simp
  | ι p =>
      intro z hz
      have hright : z * ExteriorAlgebra.ι R (p.1, 0) = 0 :=
        (mulLeft_ι_eq_zero_iff_mulRight (p.1, 0) z).1 (hz p.1)
      have hp : ExteriorAlgebra.ι R p =
          ExteriorAlgebra.ι R (p.1, 0) + ExteriorAlgebra.ι R (0, p.2) := by
        simpa using (map_add (ExteriorAlgebra.ι R) (p.1, 0) (0, p.2))
      rw [hp, mul_add, hright, zero_add]
      have hzero : ExteriorAlgebra.ι R ((0 : A), (0 : B)) = 0 := by
        simp
      simp [hzero]
  | mul a b ha hb =>
      intro z hz
      have hza : ∀ c : A, ExteriorAlgebra.ι R (c, 0) * (z * a) = 0 := by
        intro c
        rw [← mul_assoc, hz c, zero_mul]
      calc
        z * (a * b) = (z * a) * b := (mul_assoc z a b).symm
        _ = (z * a) * j b := hb (z * a) hza
        _ = (z * j a) * j b := by rw [ha z hz]
        _ = z * j (a * b) := by rw [map_mul, mul_assoc]
  | add a b ha hb =>
      intro z hz
      rw [map_add, mul_add, mul_add, ha z hz, hb z hz]

private theorem exterior_mul_eq_mul_map_snd
    {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (z y : ExteriorAlgebra R (A × B))
    (hz : ∀ a : A, ExteriorAlgebra.ι R (a, 0) * z = 0) :
    z * y = z * ExteriorAlgebra.map (LinearMap.inr R A B)
      (ExteriorAlgebra.map (LinearMap.snd R A B) y) := by
  let j : ExteriorAlgebra R (A × B) →ₐ[R] ExteriorAlgebra R (A × B) :=
    ExteriorAlgebra.map ((LinearMap.inr R A B).comp (LinearMap.snd R A B))
  have hj (y : ExteriorAlgebra R (A × B)) :
      j y = ExteriorAlgebra.map (LinearMap.inr R A B)
        (ExteriorAlgebra.map (LinearMap.snd R A B) y) := by
    rw [exteriorMap_map_apply]
  rw [← hj]
  revert z
  exact mul_eq_mul_map_snd_of_ι_mul_eq_zero

/-- The product formula after the splitting. -/
private theorem map_equiv_symm_mul_eq {R : Type u} [CommRing R] {M' : Type v} {M : Type w}
    {M'' : Type x} [AddCommGroup M'] [Module R M'] [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M''] [Module.Finite R M'']
    [Module.Projective R M''] {f : M' →ₗ[R] M} {g : M →ₗ[R] M''} {e : M ≃ₗ[R] M' × M''}
    (hmapf : ∀ z : ExteriorAlgebra R M',
      ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f z) =
        ExteriorAlgebra.map (LinearMap.inl R M' M'') z)
    (hmapg : ∀ z : ExteriorAlgebra R M,
      ExteriorAlgebra.map (LinearMap.snd R M' M'') (ExteriorAlgebra.map e.toLinearMap z) =
        ExteriorAlgebra.map g z)
    {a : determinantSubmodule (R := R) (M := M')} {b : determinantSubmodule (R := R) (M := M'')}
    {y : ExteriorAlgebra R M} (hy : ExteriorAlgebra.map g y = (b : ExteriorAlgebra R M'')) :
    ExteriorAlgebra.map e.toLinearMap ((determinantSubmoduleMapEquiv e).symm
        ((determinantSubmoduleProdEquiv (R := R) (A := M') (B := M'')).1 (a ⊗ₜ[R] b))) =
      ExteriorAlgebra.map e.toLinearMap
        (ExteriorAlgebra.map f (a : ExteriorAlgebra R M') * y) := by
  let d : determinantSubmodule (R := R) (M := M) ≃ₗ[R]
    determinantSubmodule (R := R) (M := M' × M'') := determinantSubmoduleMapEquiv e
  have hd (z : determinantSubmodule (R := R) (M := M' × M'')) :
      ExteriorAlgebra.map e.toLinearMap
        ((d.symm z : determinantSubmodule (R := R) (M := M)) : ExteriorAlgebra R M) =
      (z : ExteriorAlgebra R (M' × M'')) := by
    have h := d.apply_symm_apply z
    exact congrArg Subtype.val h
  rw [hd, map_mul, hmapf, determinantSubmoduleProdEquiv_tmul]
  have hkill (m : M') :
      ExteriorAlgebra.ι R (m, 0) *
        ExteriorAlgebra.map (LinearMap.inl R M' M'') (a : ExteriorAlgebra R M') = 0 := by
    have ha : ExteriorAlgebra.ι R m * (a : ExteriorAlgebra R M') = 0 := by
      have ha' := a.2
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at ha'
      exact ha' m
    have hm := congrArg (ExteriorAlgebra.map (LinearMap.inl R M' M'')) ha
    simpa using hm
  have hm := exterior_mul_eq_mul_map_snd
    (ExteriorAlgebra.map (LinearMap.inl R M' M'') (a : ExteriorAlgebra R M'))
    (ExteriorAlgebra.map e.toLinearMap y) hkill
  rw [hmapg, hy] at hm
  exact hm.symm

/-- A short exact sequence `0 → M' → M → M'' → 0` of finite projective modules has a canonical
determinant isomorphism. Its value on `x' ⊗ x''` is the wedge of the image of `x'` with any lift of
`x''` to the exterior algebra of `M`. See also [SGA, 6 X 5.1]. -/
@[stacks 0FJB]
public noncomputable def determinantTensorDeterminantEquivOfExact
    {R : Type u} [CommRing R]
    {M' : Type v} {M : Type w} {M'' : Type x}
    [AddCommGroup M'] [Module R M'] [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M''] [Module.Finite R M''] [Module.Projective R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    { γ : TensorProduct R
          (↥(⨅ m : M', LinearMap.ker
            (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))))
          (↥(⨅ m : M'', LinearMap.ker
            (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)))) ≃ₗ[R]
        ↥(⨅ m : M, LinearMap.ker
          (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))) //
      ∀ (x' : ↥(⨅ m : M', LinearMap.ker
            (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))))
        (x'' : ↥(⨅ m : M'', LinearMap.ker
            (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))))
        (y'' : ExteriorAlgebra R M),
        ExteriorAlgebra.map g y'' = (x'' : ExteriorAlgebra R M'') →
          ((γ (x' ⊗ₜ[R] x'') : ↥(⨅ m : M, LinearMap.ker
              (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)))) : ExteriorAlgebra R M) =
            ExteriorAlgebra.map f (x' : ExteriorAlgebra R M') * y'' } := by
  let e := exactEquivProd f g hf hfg hg
  let p := (determinantSubmoduleProdEquiv (R := R) (A := M') (B := M'')).1
  let d := determinantSubmoduleMapEquiv e
  have hef : e.toLinearMap.comp f = LinearMap.inl R M' M'' :=
    LinearMap.ext (exactEquivProd_map_f f g hf hfg hg)
  have heg : (LinearMap.snd R M' M'').comp e.toLinearMap = g := by
    ext m
    exact exactEquivProd_snd f g hf hfg hg m
  have hmapf (z : ExteriorAlgebra R M') :
      ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f z) =
        ExteriorAlgebra.map (LinearMap.inl R M' M'') z := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hef]
  have hmapg (z : ExteriorAlgebra R M) :
      ExteriorAlgebra.map (LinearMap.snd R M' M'')
        (ExteriorAlgebra.map e.toLinearMap z) = ExteriorAlgebra.map g z := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, heg]
  have heinj : Function.Injective (ExteriorAlgebra.map e.toLinearMap) :=
    ExteriorAlgebra.map_injective ⟨e.symm.toLinearMap, by ext m; simp⟩
  refine ⟨p.trans d.symm, ?_⟩
  intro a b y hy
  apply heinj
  change ExteriorAlgebra.map e.toLinearMap
      ((d.symm (p (a ⊗ₜ[R] b)) : determinantSubmodule (R := R) (M := M)) :
        ExteriorAlgebra R M) =
    ExteriorAlgebra.map e.toLinearMap
      (ExteriorAlgebra.map f (a : ExteriorAlgebra R M') * y)
  exact map_equiv_symm_mul_eq hmapf hmapg hy

end

end ProjectiveDeterminant
