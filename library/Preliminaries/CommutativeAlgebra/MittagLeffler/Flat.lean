/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.MittagLeffler.TensorProductPi

/-!
# Flat Mittag-Leffler modules

Let `M` be a flat `R`-module.

## Main results

* `Submodule.exists_fg_isLeast_mem_range_rTensor_subtype_of_mittagLeffler`: if `M` is
  Mittag-Leffler, every `x ∈ F ⊗[R] M` has a smallest submodule `F'` of `F` with `x` in the image of
  `F' ⊗[R] M`, and `F'` is finitely generated.
* `Module.mittagLeffler_iff_exists_isLeast_mem_range_rTensor_subtype`: `M` is Mittag-Leffler if and
  only if such a smallest submodule exists for all finite free modules `F`.

## References

* [Stacks Project, Tag 059S](https://stacks.math.columbia.edu/tag/059S)
* [Stacks Project, Tag 0AS6](https://stacks.math.columbia.edu/tag/0AS6)
-/

@[expose] public section

universe u v

namespace DCAG.MittagLeffler.SmallestSubmodule

open TensorProduct

section

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-! ### Exchanging the two sides of the comparison map -/

/-- The comparison map `TensorProduct.piRightHom` of Stacks 059M, read on the other side of the
tensor product: for `t : (∀ α, Q α) ⊗[R] M`, the `α`-th component of the image of `t` under
`piRightHom R R M Q ∘ TensorProduct.comm` is the image of the `α`-th projection of `t`. -/
private lemma piRightHom_comm_apply {A : Type*} {Q : A → Type*} [∀ α, AddCommGroup (Q α)]
    [∀ α, Module R (Q α)] (t : (∀ α, Q α) ⊗[R] M) (α : A) :
    TensorProduct.piRightHom R R M Q (TensorProduct.comm R (∀ α, Q α) M t) α
      = TensorProduct.comm R (Q α) M ((LinearMap.proj α).rTensor M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul p m => simp
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, map_add]

/-- Injectivity of the comparison map of Stacks 059M, read on the other side of the tensor
product: if `M` is Mittag-Leffler then an element of `(∀ α, Q α) ⊗[R] M` whose image in
`Q α ⊗[R] M` vanishes for every `α` is zero. -/
private lemma eq_zero_of_forall_rTensor_proj_eq_zero
    (hinj : ∀ (A : Type v) (Q : A → Type v) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)],
      Function.Injective (TensorProduct.piRightHom R R M Q))
    {A : Type v} {Q : A → Type v} [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)]
    {t : (∀ α, Q α) ⊗[R] M} (ht : ∀ α, (LinearMap.proj α).rTensor M t = 0) : t = 0 := by
  have h : TensorProduct.piRightHom R R M Q (TensorProduct.comm R (∀ α, Q α) M t) = 0 := by
    funext α
    rw [piRightHom_comm_apply, ht α, map_zero]
    rfl
  simpa using hinj A Q (h.trans (map_zero _).symm)

/-! ### The infimum of the submodules carrying an element -/

variable {F : Type v} [AddCommGroup F] [Module R F]

/-- The kernel of the product of the quotient maps of a family of submodules is the infimum of the
family. The one-submodule case is `Submodule.ker_mkQ`, the ideal-theoretic analogue
`Ideal.ker_Pi_Quotient_mk`. -/
private lemma ker_pi_mkQ {ι : Type*} (N : ι → Submodule R F) :
    LinearMap.ker (LinearMap.pi fun i => (N i).mkQ) = ⨅ i, N i := by
  simp [LinearMap.ker_pi]

/-- A family of submodules and the product of the quotient maps form an exact sequence
`⨅ i, N i → F → ∀ i, F ⧸ N i`. The one-submodule case is `LinearMap.exact_subtype_mkQ`. -/
private lemma exact_subtype_iInf_pi_mkQ {ι : Type*} (N : ι → Submodule R F) :
    Function.Exact (⨅ i, N i).subtype (LinearMap.pi fun i => (N i).mkQ) := by
  rw [LinearMap.exact_iff, ker_pi_mkQ, Submodule.range_subtype]

/-- An element of `F ⊗[R] M` carried by a submodule `N` dies in `(F ⧸ N) ⊗[R] M`. -/
private lemma rTensor_mkQ_eq_zero_of_mem_range {N : Submodule R F} {x : F ⊗[R] M}
    (hx : x ∈ LinearMap.range (N.subtype.rTensor M)) : N.mkQ.rTensor M x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [← LinearMap.rTensor_comp_apply, (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero]
  simp

/-- If `x ∈ F ⊗[R] M` lies in the image of `N i ⊗[R] M` for every member of a family `N` of
submodules of `F`, and `M` is flat with `TensorProduct.piRightHom` injective for every family of
`R`-modules in `Type v` — that is, `M` is a flat Mittag-Leffler module, by Stacks 059M — then `x`
lies in the image of `(⨅ i, N i) ⊗[R] M`. -/
private lemma mem_range_rTensor_subtype_iInf [Module.Flat R M]
    (hinj : ∀ (A : Type v) (Q : A → Type v) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)],
      Function.Injective (TensorProduct.piRightHom R R M Q))
    {ι : Type v} {N : ι → Submodule R F} {x : F ⊗[R] M}
    (hN : ∀ i, x ∈ LinearMap.range ((N i).subtype.rTensor M)) :
    x ∈ LinearMap.range ((⨅ i, N i).subtype.rTensor M) := by
  have hx0 : (LinearMap.pi fun i => (N i).mkQ).rTensor M x = 0 := by
    refine eq_zero_of_forall_rTensor_proj_eq_zero hinj fun i => ?_
    rw [← LinearMap.rTensor_comp_apply, LinearMap.proj_pi]
    exact rTensor_mkQ_eq_zero_of_mem_range (hN i)
  obtain ⟨y, hy⟩ := (Module.Flat.rTensor_exact M (exact_subtype_iInf_pi_mkQ N) x).mp hx0
  exact ⟨y, hy⟩

/-! ### Finiteness of the least submodule carrying an element -/

/-- A least submodule carrying `x ∈ F ⊗[R] M` is finitely generated: `x` is the image of some
`y` over it, a finitely generated submodule carrying `y` carries `x`, and minimality forces it to
be everything. -/
private lemma fg_of_isLeast_mem_range_rTensor_subtype {x : F ⊗[R] M} {N : Submodule R F}
    (h : IsLeast {N : Submodule R F | x ∈ LinearMap.range (N.subtype.rTensor M)} N) : N.FG := by
  obtain ⟨y, hy⟩ := h.1
  obtain ⟨J, hJ, hle, z, hz⟩ := Submodule.exists_fg_le_eq_rTensor_inclusion (M := M) y
  have hJmem : x ∈ LinearMap.range (J.subtype.rTensor M) := by
    refine ⟨z, ?_⟩
    rw [← hy, hz, ← LinearMap.rTensor_comp_apply, Submodule.subtype_comp_inclusion]
  exact le_antisymm hle (h.2 hJmem) ▸ hJ

end

/-! ### The main result -/

/-- Let `R` be a commutative ring, let `M` be a flat Mittag-Leffler `R`-module, let `F` be an
`R`-module and let `x ∈ F ⊗[R] M`. Then among the submodules `N ⊆ F` with `x ∈ N ⊗[R] M` — that is,
with `x` in the range of `N ⊗[R] M → F ⊗[R] M` — there is a smallest one, and it is a finite
`R`-module.

Being Mittag-Leffler is spelled out inline as condition (1) of Proposition 059E: every map
`f : P → M` from a finitely presented `R`-module dominates and is dominated by a map `g : P → Q`
into a finitely presented `R`-module, that is `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every
`R`-module `N`. -/
@[stacks 0AS6 "Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M and 05CQ;
`x ∈ N ⊗_R M` is membership in the range of `N.subtype.rTensor M`, and `smallest` is `IsLeast`.
Test data in the universe of `M` and `F`, whence `Small.{v} R`."]
public theorem _root_.Submodule.exists_fg_isLeast_mem_range_rTensor_subtype_of_mittagLeffler
    {R : Type u} [CommRing R] [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Flat R M]
    (hML : ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
      (f : P →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
        (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
          [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N))
    {F : Type v} [AddCommGroup F] [Module R F] (x : F ⊗[R] M) :
    ∃ F' : Submodule R F, F'.FG ∧
      IsLeast {N : Submodule R F | x ∈ LinearMap.range (N.subtype.rTensor M)} F' := by
  have hinj := (Module.mittagLeffler_iff_piRightHom_injective R M).mp hML
  have h : IsLeast {N : Submodule R F | x ∈ LinearMap.range (N.subtype.rTensor M)}
      (sInf {N : Submodule R F | x ∈ LinearMap.range (N.subtype.rTensor M)}) := by
    refine ⟨?_, fun N hN => sInf_le hN⟩
    rw [sInf_eq_iInf']
    exact mem_range_rTensor_subtype_iInf hinj fun i => i.2
  exact ⟨_, fg_of_isLeast_mem_range_rTensor_subtype h, h⟩

end DCAG.MittagLeffler.SmallestSubmodule

open TensorProduct

@[expose] public section

end

namespace DCAG.MittagLeffler.FlatCharacterization

open scoped TensorProduct

variable {R : Type u} [CommRing R]

section Basis

variable {ι ν F M T : Type*} [Fintype ι] [Fintype ν] [AddCommGroup F] [Module R F]
  [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] (b : Module.Basis ι R F)

/-- A sum `∑ i, b i ⊗ t i` over a finite basis of `F` vanishes exactly when every `t i` does.
This is `TensorProduct.sum_tmul_basis_left_eq_zero` for a `Fintype` index. -/
private theorem sum_tmul_eq_zero_iff (t : ι → T) :
    ∑ i, b i ⊗ₜ[R] t i = 0 ↔ ∀ i, t i = 0 := by
  refine ⟨fun h i => ?_, fun h => by simp [h]⟩
  have h0 : ((Finsupp.equivFunOnFinite.symm t).sum fun i n => b i ⊗ₜ[R] n) = 0 := by
    rwa [Finsupp.sum_fintype _ _ fun i => TensorProduct.tmul_zero T (b i)]
  simpa using congrArg (fun c : ι →₀ T => c i)
    (TensorProduct.sum_tmul_basis_left_eq_zero b _ h0)

/-- An element of `F ⊗[R] T`, for `F` free with a finite basis `b`, is `∑ i, b i ⊗ t i` for a
family `t`, unique by `sum_tmul_eq_zero_iff`; only existence is needed here. -/
private theorem exists_sum_tmul (y : F ⊗[R] T) : ∃ t : ι → T, y = ∑ i, b i ⊗ₜ[R] t i := by
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b y
  exact ⟨c, Finsupp.sum_fintype _ _ fun i => TensorProduct.tmul_zero T (b i)⟩

/-- **The pairing `Hom_R(F, M) × Hom_R(F, T) → M ⊗[R] T` is symmetric.** Under the two
identifications `F ⊗[R] T = Hom_R(F, T)` and `F ⊗[R] M = Hom_R(F, M)` afforded by a finite basis
`b` of `F`, applying `f ⊗ id_T` to the element `∑ i, b i ⊗ t i` of `F ⊗[R] T` and applying
`b.constr t ⊗ id_M` to the element `∑ i, b i ⊗ f (b i)` of `F ⊗[R] M` give the same answer,
`∑ i, f (b i) ⊗ t i`, up to the commutativity `T ⊗[R] M ≅ M ⊗[R] T`. -/
private theorem rTensor_sum_tmul_comm (f : F →ₗ[R] M) (t : ι → T) :
    (f.rTensor T) (∑ i, b i ⊗ₜ[R] t i)
      = TensorProduct.comm R T M (((b.constr R t).rTensor M) (∑ i, b i ⊗ₜ[R] f (b i))) := by
  simp only [map_sum, LinearMap.rTensor_tmul, Module.Basis.constr_basis, TensorProduct.comm_tmul]

/-- Pairing the element `∑ i, b i ⊗ t i` of `F ⊗[R] T` against a family `φ : ν → F`, read as
functionals through the dual basis of `b`, computes the values on `φ` of the map
`u = b.constr t : F → T` that `∑ i, b i ⊗ t i` corresponds to. -/
private theorem rTensor_pi_toDual_sum_tmul [DecidableEq ι] (t : ι → T) (φ : ν → F) :
    (LinearMap.rTensor T (LinearMap.pi fun a => b.toDual (φ a))) (∑ i, b i ⊗ₜ[R] t i)
      = ∑ a, Pi.basisFun R ν a ⊗ₜ[R] (b.constr R t) (φ a) := by
  classical
  simp only [map_sum, LinearMap.rTensor_tmul, Module.Basis.constr_apply_fintype,
    Module.Basis.equivFun_apply, TensorProduct.tmul_sum, Pi.basisFun_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ a : ν, Pi.single a (1 : R) ⊗ₜ[R] (b.repr (φ a) i • t i)
      = (Pi.single a (b.repr (φ a) i) : ν → R) ⊗ₜ[R] t i := fun a => by
    rw [← TensorProduct.smul_tmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [hterm, ← TensorProduct.sum_tmul, Finset.univ_sum_single]
  congr 1
  funext a
  rw [LinearMap.pi_apply, Module.Basis.toDual_apply_left]

end Basis

section LeastCarrier

variable {M G : Type*} [AddCommGroup M] [Module R M] [AddCommGroup G] [Module R G]
  {x : G ⊗[R] M} {N₀ : Submodule R G}

/-- **The mechanism of Stacks 059S.** For `M` flat and `x ∈ G ⊗[R] M` with a least carrier `N₀`,
a map `u : G → T` kills `x` after tensoring with `M` exactly when `N₀ ⊆ Ker u`. Flatness enters
through `Ker(u ⊗ id_M) = (Ker u) ⊗[R] M`, which turns the left-hand side into the statement that
`Ker u` carries `x`. -/
private theorem rTensor_eq_zero_iff_le_ker [Module.Flat R M]
    (hN₀ : IsLeast {N : Submodule R G | x ∈ LinearMap.range (N.subtype.rTensor M)} N₀)
    {T : Type*} [AddCommGroup T] [Module R T] (u : G →ₗ[R] T) :
    u.rTensor M x = 0 ↔ N₀ ≤ LinearMap.ker u := by
  refine ⟨fun hx => hN₀.2 ((Module.Flat.rTensor_exact M
    (LinearMap.exact_subtype_ker_map u) x).mp hx), fun h => ?_⟩
  obtain ⟨z, hz⟩ := hN₀.1
  rw [← hz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    show u ∘ₗ N₀.subtype = 0 from by ext w; exact h w.2]
  simp

end LeastCarrier

/-- Precomposing with a linear equivalence does not change the kernel of a tensored map. -/
private theorem ker_rTensor_equiv_comp {A B C T : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup T] [Module R T]
    (e : B ≃ₗ[R] C) (h : A →ₗ[R] B) :
    LinearMap.ker ((e.toLinearMap ∘ₗ h).rTensor T) = LinearMap.ker (h.rTensor T) := by
  rw [LinearMap.rTensor_comp]
  exact LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot_of_injective (e.rTensor T).injective)

/-- The converse half of Stacks 059S, in the shape Lemma 05CP asks for: if the submodules of a
finite free module carrying an element of its tensor product with the flat module `M` always have
a least element, then every map out of a finite free module into `M` dominates and is dominated by
a map into a finitely presented module. -/
private theorem exists_finitePresentation_ker_rTensor_eq [Small.{v} R] {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Flat R M]
    (h₂ : ∀ (F : Type v) [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
      (x : F ⊗[R] M), ∃ F' : Submodule R F,
        IsLeast {N : Submodule R F | x ∈ LinearMap.range (N.subtype.rTensor M)} F')
    (F : Type v) [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    (f : F →ₗ[R] M) :
    ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.FinitePresentation R Q)
      (g : F →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N] [Module R N],
        LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N) := by
  classical
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type v) (_ : Fintype ι), Nonempty (Module.Basis ι R F) :=
    ⟨Module.Free.ChooseBasisIndex R F, inferInstance, ⟨Module.Free.chooseBasis R F⟩⟩
  obtain ⟨N₀, hN₀⟩ := h₂ F (∑ i, b i ⊗ₜ[R] f (b i))
  obtain ⟨k, φ, hφ⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (DCAG.MittagLeffler.SmallestSubmodule.fg_of_isLeast_mem_range_rTensor_subtype hN₀)
  have hfree : Module.Free R (Shrink.{v} R) := Module.Free.of_equiv (Shrink.linearEquiv R R).symm
  have hfin : Module.Finite R (Shrink.{v} R) := Module.Finite.equiv (Shrink.linearEquiv R R).symm
  refine ⟨Fin k → Shrink.{v} R, inferInstance, inferInstance,
    Module.finitePresentation_of_projective R _,
    (LinearEquiv.piCongrRight fun _ => Shrink.linearEquiv R R).symm.toLinearMap ∘ₗ
      LinearMap.pi fun a => b.toDual (φ a), ?_⟩
  intro T _ _
  rw [ker_rTensor_equiv_comp]
  ext y
  obtain ⟨t, rfl⟩ := exists_sum_tmul b y
  simp only [LinearMap.mem_ker]
  calc (f.rTensor T) (∑ i, b i ⊗ₜ[R] t i) = 0
      ↔ ((b.constr R t).rTensor M) (∑ i, b i ⊗ₜ[R] f (b i)) = 0 := by
        rw [rTensor_sum_tmul_comm]
        exact map_eq_zero_iff _ (TensorProduct.comm R T M).injective
    _ ↔ N₀ ≤ LinearMap.ker (b.constr R t) := rTensor_eq_zero_iff_le_ker hN₀ _
    _ ↔ ∀ a, (b.constr R t) (φ a) = 0 := by
        rw [← hφ, Submodule.span_le]; simp [Set.subset_def, SetLike.mem_coe]
    _ ↔ (LinearMap.rTensor T (LinearMap.pi fun a => b.toDual (φ a)))
          (∑ i, b i ⊗ₜ[R] t i) = 0 := by
        rw [rTensor_pi_toDual_sum_tmul, sum_tmul_eq_zero_iff]

/-- Let `R` be a commutative ring and let `M` be a flat `R`-module. Then `M` is Mittag-Leffler if
and only if for every finite free `R`-module `F` and every `x ∈ F ⊗[R] M` there is a smallest
submodule `F'` of `F` with `x ∈ F' ⊗[R] M` — that is, with `x` in the range of
`F' ⊗[R] M → F ⊗[R] M`.

Being Mittag-Leffler is spelled out inline as condition (1) of Proposition 059E: every map
`f : P → M` from a finitely presented `R`-module dominates and is dominated by a map `g : P → Q`
into a finitely presented `R`-module, that is `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every
`R`-module `N`. This is Definition 059F, `IsMittagLeffler`, by `isMittagLeffler_def_iff`. -/
@[stacks 059S "Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M and
0AS6; `finite free` is `Module.Free` and `Module.Finite`, `x ∈ F' ⊗_R M` is membership in the
range of `F'.subtype.rTensor M`, and `smallest` is `IsLeast`. Test data in the universe of `M`,
whence `Small.{v} R`."]
public theorem _root_.Module.mittagLeffler_iff_exists_isLeast_mem_range_rTensor_subtype (R : Type u)
    [CommRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Flat R M] :
    (∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
        (f : P →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
          (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
            [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) ↔
      ∀ (F : Type v) [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
        (x : F ⊗[R] M), ∃ F' : Submodule R F,
          IsLeast {N : Submodule R F | x ∈ LinearMap.range (N.subtype.rTensor M)} F' := by
  refine ⟨fun hML F _ _ _ _ x => ?_, fun h₂ => ?_⟩
  · obtain ⟨F', -, hF'⟩ :=
      Submodule.exists_fg_isLeast_mem_range_rTensor_subtype_of_mittagLeffler hML x
    exact ⟨F', hF'⟩
  · rw [Module.mittagLeffler_iff_forall_finite_free]
    exact fun F _ _ _ _ f => exists_finitePresentation_ker_rTensor_eq h₂ F f

end DCAG.MittagLeffler.FlatCharacterization

open TensorProduct

@[expose] public section

end
