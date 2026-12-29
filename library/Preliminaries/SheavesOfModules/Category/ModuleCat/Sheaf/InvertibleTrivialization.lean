/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleTrivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Trivializing an invertible module along a nonvanishing section

Let `(X, O_X)` be a ringed space all of whose stalks `O_{X,x}` are local rings, let `L` be an
invertible sheaf of `O_X`-modules and let `s ∈ Γ(X, L)` be a global section. The nonvanishing
locus `X_s = {x | s_x ∉ 𝔪_x L_x}` is open by
`DCAG.SheafOfModules.isOpen_nonvanishingLocus`
(`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/FinitePresentationStalk.lean`).
This file proves
the two remaining assertions of [Stacks, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY):

* the map `s : O_{X_s} → L|_{X_s}` is an isomorphism, and
* there is a section `s'` of the inverse of `L` over `X_s` with `⟨s, s'⟩ = 1`.

Both reduce to one piece of commutative algebra. If `Θ : M ⊗_R P ≃ R` is a pairing of
`R`-modules and `s ∈ M`, `n ∈ P` satisfy `Θ (s ⊗ n) = 1`, then `r ↦ r • s` is a bijection
`R → M` (`DCAG.SheafOfModules.bijective_toSpanSingleton`); no local-ring and no finiteness
hypothesis is needed, because `Θ.symm 1 = s ⊗ n` turns the automorphism
`DCAG.SheafOfModules.pairingAut Θ` of `M` into the map `m ↦ Θ (m ⊗ n) • s`. Specialized at a
stalk, where such an `n` exists exactly on `X_s`
(`DCAG.SheafOfModules.mem_nonvanishingLocus_iff`), this says that `s` generates `L_x` freely,
hence the stalk of `s : O_X → L` is bijective at every point of `X_s`.

## Main definitions

* `DCAG.SheafOfModules.globalGerm`: the germ at `x` of a global section of a sheaf of modules.

## Main results

* `DCAG.SheafOfModules.bijective_toSpanSingleton`: the algebraic core — a section pairing to
  `1` is a basis.
* `DCAG.SheafOfModules.bijective_stalkMapL_of_mem_nonvanishingLocus`: at a point of the
  nonvanishing locus the stalk of `s : O_X → L` is bijective.

## Implementation notes

* **The inverse module is taken as data.** Stacks phrases the last clause as "there exists a
  section `s'` of `L^{⊗ -1}` over `X_s` such that `s' (s|_{X_s}) = 1`". The integer tensor
  powers of an invertible module are Tag 01CU, which is not formalized on this branch, so the
  statement here quantifies over *any* sheaf of modules `N` together with a trivialization
  `ψ : L ⊗_{O_X} N ≅ O_X` — which is exactly what invertibility supplies, by Tag 0B8K
  (`DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit`), and what Stacks' own proof
  uses `L^{⊗ -1}` for (via Tag 01CT). This is a generalization, not a weakening: once `L^{⊗ -1}`
  and the Tag 01CT isomorphism `L ⊗ L^{⊗ -1} ≅ O_X` are available, instantiating `N` at
  `L^{⊗ -1}` gives the literal Stacks statement.
* **Restriction to an open is the over-site pushforward.** `L|_{X_s}` is
  `SheafOfModules.over L X_s`, the restriction along `Over.forget X_s` of Mathlib's
  `SheafOfModules.overFunctor`; the morphism `s|_{X_s}` is `SheafOfModules.Hom.over`. On
  underlying presheaves of abelian groups this is literally reindexing, which is why
  `DCAG.SheafOfModules.over_app_eq` is `rfl` and the isomorphism statement reduces to
  bijectivity of `s` on every open contained in `X_s`.
* The reduction from stalks to sections is Mathlib's
  `TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective`, applied to the sheaf of abelian
  groups `SheafOfModules.toSheaf.obj L`; the gluing of the inverse sections is
  `TopCat.Sheaf.existsUnique_gluing'` and `TopCat.Sheaf.eq_of_locally_eq'` for the same sheaf.
  Nothing here needs the Nakayama argument of the Stacks proof, which would require `L_x` to be
  finitely generated (see the implementation notes of
  `library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/InvertibleRankOne.lean`).
* Universes are those of the Stacks Tag 01CB formalization: everything is stated for
  `RingedSpace.{u, u}` and `SheafOfModules.{u}`, since the site `Opens X` forces the carrier,
  ring and module universes to agree. Nothing is specialized further.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory TensorProduct Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

section LocalAlgebra

variable {R : Type u} [CommRing R] {M P : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

/-- If `s ⊗ n` pairs to `1` under `Θ`, then `Θ.symm 1 = s ⊗ n` and the automorphism
`pairingAut Θ` of `M` is the map `m ↦ Θ (m ⊗ n) • s`. -/
lemma pairingAut_apply_of_tmul_eq_one (Θ : M ⊗[R] P ≃ₗ[R] R) {s : M} {n : P}
    (h : Θ (s ⊗ₜ n) = 1) (m : M) :
    pairingAut Θ m = Θ (m ⊗ₜ n) • s := by
  have hsymm : Θ.symm 1 = s ⊗ₜ n := by rw [← h, Θ.symm_apply_apply]
  rw [pairingAut_apply, hsymm, tensorContract_apply]

/-- **The algebraic core of Tag 01CY.** If `Θ : M ⊗_R P ≃ R` and `Θ (s ⊗ n) = 1`, then `s` is a
basis of `M`: the map `r ↦ r • s` is bijective. Injectivity pairs with `n`; surjectivity is the
bijectivity of `pairingAut Θ`, which by `pairingAut_apply_of_tmul_eq_one` is `m ↦ Θ (m ⊗ n) • s`.
No local-ring or finiteness hypothesis is used. -/
theorem bijective_toSpanSingleton (Θ : M ⊗[R] P ≃ₗ[R] R) {s : M} {n : P}
    (h : Θ (s ⊗ₜ n) = 1) :
    Function.Bijective (LinearMap.toSpanSingleton R M s) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_,
    fun m => ⟨Θ ((pairingAut Θ).symm m ⊗ₜ n), ?_⟩⟩
  · have key : Θ ((r • s) ⊗ₜ[R] n) = r := by
      rw [← TensorProduct.smul_tmul' r s n, map_smul, h, smul_eq_mul, mul_one]
    rw [LinearMap.toSpanSingleton_apply] at hr
    rw [← key, hr, TensorProduct.zero_tmul, map_zero]
  · rw [LinearMap.toSpanSingleton_apply, ← pairingAut_apply_of_tmul_eq_one Θ h,
      LinearEquiv.apply_symm_apply]

end LocalAlgebra

section Trivialization

open DCAG.SheafOfModules.TensorStalkRingedSpace

variable {X : RingedSpace.{u, u}}

/-- The germ at `x` of the global section `s`. -/
noncomputable def globalGerm (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : L.sections) (x : X.carrier) : grpStalk X L.val x :=
  grpGerm X L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤))

/-- The morphism `O_X → L` attached to a global section `s` sends the unit section to `s`.

The name says `unitSection` rather than `one` because `DCAG.SheafOfModules
.unitHomEquiv_symm_app_one` is already taken, in
`Preliminaries.ModulesOnSites.Sheaf.InvertibleLocalSummand`, by the *presheaf*-level
statement over a general site, which evaluates at `1 : O.obj W`. This one is sheaf-level over a
ringed space and evaluates at `unitSection X U`, so the two are not interchangeable and neither
subsumes the other. -/
lemma unitHomEquiv_symm_app_unitSection (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : L.sections) (U : Opens X.carrier) :
    ((L.unitHomEquiv.symm s).val.app (op U)).hom (unitSection X U) = s.eval (op U) := by
  have := _root_.SheafOfModules.unitHomEquiv_apply_coe L (L.unitHomEquiv.symm s) (op U)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- The stalk of the morphism `s : O_X → L` carries the germ of the unit section to the germ
of `s`. -/
lemma stalkMapL_unitGerm (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : L.sections) (x : X.carrier) :
    stalkMapL X (_root_.SheafOfModules.unit (structureSheafRing X)).val L.val
        (L.unitHomEquiv.symm s).val x (unitGerm X x) = globalGerm L s x := by
  rw [globalGerm, unitGerm,
    stalkMapL_germ X (L.unitHomEquiv.symm s).val x ⊤ trivial (unitSection X ⊤),
    unitHomEquiv_symm_app_unitSection]

/-- `unitStalkLinearEquiv` is multiplication by the germ of the unit section. -/
lemma unitStalkLinearEquiv_apply (x : X.carrier) (r : ringStalk X x) :
    unitStalkLinearEquiv X x r = r • unitGerm X x := rfl

/-- Through the identification of `(O_X)_x` with the stalk of the structure sheaf viewed as a
module over itself, the stalk of `s : O_X → L` is `r ↦ r • s_x`. -/
lemma stalkMapL_unitStalkLinearEquiv
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : L.sections) (x : X.carrier) (r : ringStalk X x) :
    stalkMapL X (_root_.SheafOfModules.unit (structureSheafRing X)).val L.val
        (L.unitHomEquiv.symm s).val x (unitStalkLinearEquiv X x r)
      = LinearMap.toSpanSingleton (ringStalk X x) (grpStalk X L.val x) (globalGerm L s x) r := by
  rw [unitStalkLinearEquiv_apply, map_smul, stalkMapL_unitGerm,
    LinearMap.toSpanSingleton_apply]

/-- The stalk map of a morphism of sheaves of modules, computed in sheaves of abelian groups,
is the `O_{X,x}`-linear stalk map of Tag 01CB. -/
lemma bijective_stalkFunctor_iff (F G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (φ : F ⟶ G) (x : X.carrier) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((_root_.SheafOfModules.toSheaf (structureSheafRing X)).map φ).hom)
      ↔ Function.Bijective (stalkMapL X F.val G.val φ.val x) := Iff.rfl

variable {L N : _root_.SheafOfModules.{u} (structureSheafRing X)}
  (ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ _root_.SheafOfModules.unit (structureSheafRing X))

/-- A local section pairing to the unit section with `s` pairs to `1` with the germ of `s`. -/
lemma stalkPairing_globalGerm (s : L.sections) (x : X.carrier) (W : Opens X.carrier)
    (hxW : x ∈ W) (b : N.val.obj (op W))
    (hb : tensorPairing ψ W (s.eval (op W)) b = unitSection X W) :
    stalkPairing ψ x (globalGerm L s x ⊗ₜ[ringStalk X x] grpGerm X N.val x W hxW b) = 1 := by
  rw [globalGerm, ← grpGerm_eval s x W hxW, stalkPairing_germ, hb]
  exact map_one (ringGerm X x W hxW)

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

include ψ in
/-- At a point of the nonvanishing locus, the stalk of the map `s : O_X → L` is bijective. -/
theorem bijective_stalkMapL_of_mem_nonvanishingLocus (s : L.sections) (x : X.carrier)
    (hx : x ∈ nonvanishingLocus L s) :
    Function.Bijective (stalkMapL X (_root_.SheafOfModules.unit (structureSheafRing X)).val L.val
      (L.unitHomEquiv.symm s).val x) := by
  obtain ⟨W, hxW, b, hb⟩ := (mem_nonvanishingLocus_iff ψ s x).mp hx
  have hcomp : (stalkMapL X (_root_.SheafOfModules.unit (structureSheafRing X)).val L.val
        (L.unitHomEquiv.symm s).val x) ∘ (unitStalkLinearEquiv X x)
      = LinearMap.toSpanSingleton (ringStalk X x) (grpStalk X L.val x) (globalGerm L s x) :=
    funext (stalkMapL_unitStalkLinearEquiv L s x)
  refine (Function.Bijective.of_comp_iff _ (unitStalkLinearEquiv X x).bijective).mp ?_
  rw [hcomp]
  exact bijective_toSpanSingleton (stalkPairing ψ x) (stalkPairing_globalGerm ψ s x W hxW b hb)

end Trivialization

end DCAG.SheafOfModules
