/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/LowDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.StructureSheaf

/-!
# The sheaf associated to a module in another universe

Mathlib's `AlgebraicGeometry.tilde` takes an `A`-module in the universe of `A`. This file defines
the underlying presheaf of abelian groups on `Spec A` for an `A`-module `M` in any universe: its
sections on `U` are the families `(s_𝔭)`, `𝔭 ∈ U`, with `s_𝔭 ∈ M_𝔭` that are fractions locally on
`U`.

## Main definitions

* `DCAG.LocalCohomology.moduleSections`: the `A`-module of sections on an open of `Spec A`.
* `DCAG.LocalCohomology.associatedAbPresheaf`: the presheaf of abelian groups.
* `DCAG.LocalCohomology.associatedAbPresheafMap`: the morphism of presheaves that a morphism of
  modules induces.

## References

* [Stacks Project, Tag 01HR](https://stacks.math.columbia.edu/tag/01HR)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u v

namespace DCAG.LocalCohomology

variable {A : Type u} [CommRing A]

/-- A family `(s_𝔭)`, `𝔭 ∈ U`, with `s_𝔭 ∈ M_𝔭` is a fraction if there are `m ∈ M` and `a ∈ A` with
`a ∉ 𝔭` and `s_𝔭 = m / a` for all `𝔭 ∈ U`. -/
def moduleIsFractionPrelocal (M : ModuleCat.{v} A) :
    TopCat.PrelocalPredicate
      (fun x : PrimeSpectrum.Top A ↦ LocalizedModule x.asIdeal.primeCompl M) where
  pred {_} s := ∃ m a, ∀ x, ∃ ha : a ∉ x.1.asIdeal,
    s x = LocalizedModule.mk m ⟨a, ha⟩
  res := by rintro V U i s ⟨m, a, h⟩; exact ⟨m, a, fun x ↦ h (i x)⟩

/-- The `A`-module of families `(s_𝔭)`, `𝔭 ∈ U`, with `s_𝔭 ∈ M_𝔭` that are fractions locally on
`U`. -/
def moduleSections (M : ModuleCat.{v} A) (U : Opens (PrimeSpectrum.Top A)) :
    Submodule A (∀ x : U, LocalizedModule x.1.asIdeal.primeCompl M) where
  carrier := {s | (moduleIsFractionPrelocal M).sheafify.pred s}
  add_mem' {a b} ha hb x := by
    obtain ⟨Va, ma, ia, ra, sa, wa⟩ := ha x
    obtain ⟨Vb, mb, ib, rb, sb, wb⟩ := hb x
    refine ⟨Va ⊓ Vb, ⟨ma, mb⟩, Opens.infLELeft _ _ ≫ ia,
      sb • ra + sa • rb, sa * sb, fun x ↦ ?_⟩
    obtain ⟨hsax, hsa⟩ := wa ⟨x.1, x.2.1⟩
    obtain ⟨hsbx, hsb⟩ := wb ⟨x.1, x.2.2⟩
    exact ⟨x.1.asIdeal.primeCompl.mul_mem hsax hsbx,
      congr($hsa + $hsb).trans (LocalizedModule.mk_add_mk ..)⟩
  zero_mem' x := ⟨U, x.2, 𝟙 _, 0, 1, fun y ↦ by simp [Ideal.IsPrime.one_notMem]⟩
  smul_mem' r {a} ha x := by
    obtain ⟨V, m, i, ra, sa, wa⟩ := ha x
    exact ⟨V, m, i, r • ra, sa, fun x ↦ ⟨(wa x).1,
      congr(r • $((wa x).2)).trans (LocalizedModule.smul'_mk ..)⟩⟩

/-- The presheaf of abelian groups `U ↦ moduleSections M U` on `Spec A`, which underlies the sheaf
of modules associated to `M`. -/
def associatedAbPresheaf (M : ModuleCat.{v} A) :
    TopCat.Presheaf AddCommGrpCat.{max u v} (PrimeSpectrum.Top A) where
  obj U := AddCommGrpCat.of (moduleSections M U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨fun x ↦ s.1 (i.unop x),
        (moduleIsFractionPrelocal M).sheafify.res i.unop s.1 s.2⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The morphism `associatedAbPresheaf M ⟶ associatedAbPresheaf N` given by the localizations
`g_𝔭 : M_𝔭 ⟶ N_𝔭` of a morphism `g : M ⟶ N`. -/
def associatedAbPresheafMap {M N : ModuleCat.{v} A} (g : M ⟶ N) :
    associatedAbPresheaf M ⟶ associatedAbPresheaf N where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨fun x ↦ IsLocalizedModule.map x.1.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N) g.hom (s.1 x), by
        intro x
        obtain ⟨V, hx, i, m, a, h⟩ := s.2 x
        refine ⟨V, hx, i, g m, a, fun y ↦ ⟨(h y).1, ?_⟩⟩
        exact (congrArg (IsLocalizedModule.map y.1.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N) g.hom)
          (h y).2).trans (IsLocalizedModule.map_LocalizedModules _ _ _ _)⟩
      map_zero' := by apply Subtype.ext; funext x; exact map_zero _
      map_add' s t := by apply Subtype.ext; funext x; exact map_add _ _ _ }
  naturality {U V} i := by ext s; rfl

end DCAG.LocalCohomology
