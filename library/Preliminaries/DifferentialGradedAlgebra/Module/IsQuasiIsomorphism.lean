/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyPGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the criterion for
quasi-isomorphisms, in a module of its own; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Quasi-isomorphisms of differential graded modules in terms of cocycles

A homomorphism of differential graded modules is a quasi-isomorphism if every cocycle of the target
is cohomologous to the image of a cocycle, and every cocycle whose image is a coboundary is a
coboundary.

## Main definitions

* `DifferentialGradedModule.IsQuasiIsomorphism`: this criterion

## Main results

* `DifferentialGradedModule.quasiIso_iff_isQuasiIsomorphism`: it holds if and only if the map of
  cochain complexes is a quasi-isomorphism
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {R : Type u} [CommRing R]

/-- The map `M ⧸ p → N ⧸ q` induced by `f` is bijective if and only if every element of `N` is the
image of an element of `M` modulo `q`, and every element of `M` with image in `q` lies in `p`. -/
private theorem Submodule.mapQ_bijective_iff {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : Submodule R M) (q : Submodule R N) (f : M →ₗ[R] N)
    (h : p ≤ q.comap f) : Function.Bijective (p.mapQ q f h) ↔
      (∀ y, ∃ x, f x - y ∈ q) ∧ ∀ x, f x ∈ q → x ∈ p := by
  refine ⟨fun H ↦ ⟨fun y ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨hsurj, hinj⟩ ↦
    ⟨(injective_iff_map_eq_zero (p.mapQ q f h)).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := H.2 (Submodule.Quotient.mk y)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨x, (Submodule.Quotient.eq q).mp hc⟩
  · exact (Submodule.Quotient.mk_eq_zero p).mp <| H.1 <|
      ((Submodule.Quotient.mk_eq_zero q).mpr hx).trans (map_zero _).symm
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero p).mpr (hinj x ((Submodule.Quotient.mk_eq_zero q).mp hx))
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨Submodule.Quotient.mk x, (Submodule.Quotient.eq q).mpr hx⟩

/-- A morphism of short complexes of modules is a quasi-isomorphism if and only if every cycle of
the target is the image of a cycle modulo a boundary, and every cycle whose image is a boundary is
a boundary. -/
private theorem CategoryTheory.ShortComplex.quasiIso_iff_forall_exists
    {S T : ShortComplex (ModuleCat.{w} R)} (φ : S ⟶ T) : ShortComplex.QuasiIso φ ↔
      (∀ y : T.X₂, T.g.hom y = 0 →
        ∃ x : S.X₂, S.g.hom x = 0 ∧ ∃ w : T.X₁, T.f.hom w = φ.τ₂.hom x - y) ∧
      ∀ x : S.X₂, S.g.hom x = 0 → (∃ w : T.X₁, T.f.hom w = φ.τ₂.hom x) →
        ∃ v : S.X₁, S.f.hom v = x := by
  have hg (x : S.X₂) : T.g.hom (φ.τ₂.hom x) = φ.τ₃.hom (S.g.hom x) :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp φ.comm₂₃) x
  have hf (v : S.X₁) : T.f.hom (φ.τ₁.hom v) = φ.τ₂.hom (S.f.hom v) :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp φ.comm₁₂) v
  let φK : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom :=
    φ.τ₂.hom.restrict fun x hx ↦ by rw [LinearMap.mem_ker, hg, LinearMap.mem_ker.mp hx, map_zero]
  have hφK : LinearMap.range S.moduleCatToCycles ≤
      (LinearMap.range T.moduleCatToCycles).comap φK := by
    rintro _ ⟨v, rfl⟩
    exact ⟨φ.τ₁.hom v, Subtype.ext (hf v)⟩
  let γ : ShortComplex.LeftHomologyMapData φ S.moduleCatLeftHomologyData
    T.moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom φK
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ φK hφK)
      commi := rfl
      commf' := by ext v; exact Subtype.ext (hf v).symm
      commπ := rfl }
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  refine (Submodule.mapQ_bijective_iff _ _ φK hφK).trans (and_congr ?_ ?_)
  · exact ⟨fun h y hy ↦ let ⟨x, w, hw⟩ := h ⟨y, hy⟩; ⟨x.1, x.2, w, congrArg Subtype.val hw⟩,
      fun h y ↦ let ⟨x, hx, w, hw⟩ := h y.1 y.2; ⟨⟨x, hx⟩, w, Subtype.ext hw⟩⟩
  · exact ⟨fun h x hx ⟨w, hw⟩ ↦ let ⟨v, hv⟩ := h ⟨x, hx⟩ ⟨w, Subtype.ext hw⟩;
        ⟨v, congrArg Subtype.val hv⟩,
      fun h x ⟨w, hw⟩ ↦ let ⟨v, hv⟩ := h x.1 x.2 ⟨w, congrArg Subtype.val hw⟩; ⟨v, Subtype.ext hv⟩⟩

namespace DifferentialGradedModule

variable {A : DifferentialGradedAlgebra.{u, v} R}

/-- The criterion for quasi-isomorphisms in terms of cocycles: every homogeneous cocycle of the
target is cohomologous to the image of a cocycle, and every homogeneous cocycle whose image is a
coboundary is a coboundary. It is equivalent to `QuasiIso` of the map of cochain complexes, by
`quasiIso_iff_isQuasiIsomorphism`. -/
def IsQuasiIsomorphism {M N : DifferentialGradedModule.{u, v, w} A} (f : Hom M N) : Prop :=
  ∀ n : ℤ,
    (∀ y : N.M, y ∈ N.grading n → N.d y = 0 →
      ∃ x : M.M, x ∈ M.grading n ∧ M.d x = 0 ∧
        ∃ z : N.M, z ∈ N.grading (n - 1) ∧ N.d z = y - f.toFun x) ∧
    (∀ x : M.M, x ∈ M.grading n → M.d x = 0 →
      (∃ z : N.M, z ∈ N.grading (n - 1) ∧ N.d z = f.toFun x) →
        ∃ z : M.M, z ∈ M.grading (n - 1) ∧ M.d z = x)

/-- A homomorphism is a quasi-isomorphism of cochain complexes if and only if it satisfies the
criterion in terms of cocycles. -/
theorem quasiIso_iff_isQuasiIsomorphism {M N : DifferentialGradedModule.{u, v, w} A} (f : M ⟶ N) :
    QuasiIso ((forgetToCochainComplex A).map f) ↔ IsQuasiIsomorphism f := by
  have hd {P : DifferentialGradedModule.{u, v, w} A} {k m : ℤ} (hm : k + 1 = m)
      (x : P.grading k) (y : P.grading m) :
      (P.toCochainComplex.d k m).hom x = y ↔ P.d x.val = y.val := by
    refine Subtype.ext_iff.trans ?_
    rw [← toCochainComplex_d_apply P hm]
  refine (quasiIso_iff _).trans (forall_congr' fun n ↦ ?_)
  refine (quasiIsoAt_iff' f.toCochainMap (n - 1) n (n + 1) (by simp) (by simp)).trans <|
    (ShortComplex.quasiIso_iff_forall_exists _).trans (and_congr ⟨fun h y hy hdy ↦ ?_,
      fun h y hy ↦ ?_⟩ ⟨fun h x hx hdx ⟨z, hz, hdz⟩ ↦ ?_, fun h x hx ⟨z, hz⟩ ↦ ?_⟩)
  · obtain ⟨x, hx, z, hz⟩ := h (⟨y, hy⟩ : N.grading n) ((hd rfl _ 0).2 hdy)
    exact ⟨x.val, x.property, (hd rfl _ 0).1 hx, -z.val, neg_mem z.property, (map_neg _ _).trans
      ((congrArg Neg.neg ((hd (by lia) _ _).1 hz)).trans (neg_sub _ _))⟩
  · obtain ⟨x, hx, hdx, z, hz, hzy⟩ := h y.val y.property ((hd rfl _ 0).1 hy)
    exact ⟨⟨x, hx⟩, (hd rfl _ 0).2 hdx, ⟨-z, neg_mem hz⟩, (hd (by lia) _ _).2 ((map_neg _ _).trans
      ((congrArg Neg.neg hzy).trans (neg_sub _ _)))⟩
  · obtain ⟨v, hv⟩ := h (⟨x, hx⟩ : M.grading n) ((hd rfl _ 0).2 hdx)
      ⟨(⟨z, hz⟩ : N.grading (n - 1)), (hd (by lia) _ _).2 hdz⟩
    exact ⟨v.val, v.property, (hd (by lia) _ _).1 hv⟩
  · obtain ⟨v, hv, hdv⟩ := h x.val x.property ((hd rfl _ 0).1 hx)
      ⟨z.val, z.property, (hd (by lia) _ _).1 hz⟩
    exact ⟨⟨v, hv⟩, (hd (by lia) _ _).2 hdv⟩

/-- A homomorphism that satisfies the criterion in terms of cocycles is a quasi-isomorphism of
cochain complexes. -/
theorem quasiIso_of_isQuasiIsomorphism {M N : DifferentialGradedModule.{u, v, w} A} (f : M ⟶ N)
    (hf : IsQuasiIsomorphism f) : QuasiIso ((forgetToCochainComplex A).map f) :=
  (quasiIso_iff_isQuasiIsomorphism f).2 hf

/-- A quasi-isomorphism of cochain complexes satisfies the criterion in terms of cocycles. -/
theorem isQuasiIsomorphism_of_quasiIso {M N : DifferentialGradedModule.{u, v, w} A} (f : M ⟶ N)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) : IsQuasiIsomorphism f :=
  (quasiIso_iff_isQuasiIsomorphism f).1 hf

end DifferentialGradedModule
