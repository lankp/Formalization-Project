/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FreeStalkBasis/LocalRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.SheavesOfModules.LocallyFree

/-!
# A finite locally free sheaf of rank `n` has a local basis of germs

Let `X` be a scheme and let `ℰ` be a sheaf of `𝒪_X`-modules which is finite locally free of
rank `n`. Then every point `x` has an open neighbourhood `W` carrying `n` sections
`a : Fin n → Γ(ℰ, W)` whose germs at `x` form an `𝒪_{X,x}`-basis of the stalk `ℰ_x`, in the
form that `c ↦ ∑ j, c j • germ_x (a j)` is a bijection `(Fin n → 𝒪_{X,x}) → ℰ_x`.

## Main results

* `DCAG.SheafOfModules.exists_sections_germ_basis_of_nonempty_stalkBasis`: on a ringed space,
  a basis of a stalk indexed by `Fin n` is realised by `n` sections on a neighbourhood.
* `AlgebraicGeometry.nonempty_stalkBasis_of_isFiniteLocallyFreeOfRank`: the stalk of a finite
  locally free module of rank `n` admits a basis indexed by `Fin n`.
* `AlgebraicGeometry.exists_germ_basis_of_isFiniteLocallyFreeOfRank`: a finite locally free
  module of rank `n` has, around every point, `n` sections whose germs form a basis of the stalk.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}}

/-- If the stalk `ℰ_x` has a basis over `𝒪_{X,x}` indexed by `Fin n`, then there are an open
`W ∋ x` and sections `a : Fin n → ℰ(W)` such that `c ↦ ∑ j, c j • germ_x (a j)` is a bijection
`(Fin n → 𝒪_{X,x}) → ℰ_x`. -/
theorem exists_sections_germ_basis_of_nonempty_stalkBasis
    (E : _root_.SheafOfModules.{u} (structureSheafRing X)) {n : ℕ} (x : X.carrier)
    (hbas : Nonempty (Module.Basis (Fin n) (ringStalk X x) (grpStalk X E.val x))) :
    ∃ (W : Opens X.carrier) (hx : x ∈ W) (a : Fin n → E.val.obj (op W)),
      Function.Bijective fun c : Fin n → ringStalk X x =>
        ∑ j, c j • grpGerm X E.val x W hx (a j) := by
  obtain ⟨bas⟩ := hbas
  choose V hV m hm using fun j : Fin n =>
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) E.val.presheaf (bas j)
  obtain ⟨W, hxW, hle⟩ := exists_nbhd_le x V hV
  refine ⟨W, hxW, fun j => E.val.map (homOfLE (hle j)).op (m j), ?_⟩
  have ha : ∀ j, grpGerm X E.val x W hxW (E.val.map (homOfLE (hle j)).op (m j)) = bas j :=
    fun j => (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) E.val.presheaf
      (homOfLE (hle j)) x hxW (m j)).trans (hm j)
  have hfun : (fun c : Fin n → ringStalk X x =>
      ∑ j, c j • grpGerm X E.val x W hxW (E.val.map (homOfLE (hle j)).op (m j)))
      = bas.equivFun.symm := by
    funext c
    rw [bas.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun z => c j • z) (ha j)
  rw [hfun]
  exact bas.equivFun.symm.bijective

end DCAG.SheafOfModules

namespace AlgebraicGeometry

/-- The stalk at `x` of a finite locally free sheaf of modules of rank `n` on a scheme has a
basis indexed by `Fin n` over the local ring `𝒪_{X,x}`. -/
theorem nonempty_stalkBasis_of_isFiniteLocallyFreeOfRank {X : Scheme.{u}}
    (E : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (n : ℕ)
    (hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (R := structureSheafRing X.toRingedSpace) E n) (x : X) :
    Nonempty (Module.Basis (Fin n) (ringStalk X.toRingedSpace x)
      (grpStalk X.toRingedSpace E.val x)) := by
  rw [show DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace E.val x
      = PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.toRingedSpace.presheaf) E.val x from
        DCAG.SheafOfModules.stalkModule_eq X.toRingedSpace E.val x]
  obtain ⟨q, hq, hr⟩ := hE.exists_isFiniteLocallyFreeOfRankData
  have hflf : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E :=
    { exists_isFiniteLocallyFreeData :=
        ⟨q, hq, { isFiniteType := fun i => ⟨Finite.of_equiv (Fin n) (hr i).some.symm⟩ }⟩ }
  obtain ⟨hft, hfree, -⟩ :=
    @Scheme.Modules.isFiniteType_and_free_stalks_and_isLocallyConstant_fiberRank X E hflf
  let A := ToType (ringStalk X.toRingedSpace x)
  let M := ToType (grpStalk X.toRingedSpace E.val x)
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.toRingedSpace.presheaf) E.val x
  have : Module.Free A M := hfree x
  have : _root_.SheafOfModules.IsFiniteType.{u, u, u} E := hft
  have : Module.Finite A M := _root_.SheafOfModules.finite_stalk X.sheaf E x
  have : IsLocalRing A := X.isLocalRing x
  let b := Module.Free.chooseBasis A M
  let : Fintype (Module.Free.ChooseBasisIndex A M) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex A M) = n :=
    (Module.finrank_eq_card_chooseBasisIndex A M).symm.trans
      ((@Scheme.Modules.fiberRank_eq_finrank_stalk X E x hft (hfree x)).symm.trans
        (@Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank X E n hE x))
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hcard)⟩

/-- A finite locally free sheaf of modules `ℰ` of rank `n` on a scheme has, around every point
`x`, an open `W` and sections `a : Fin n → ℰ(W)` such that `c ↦ ∑ j, c j • germ_x (a j)` is a
bijection `(Fin n → 𝒪_{X,x}) → ℰ_x`. -/
theorem exists_germ_basis_of_isFiniteLocallyFreeOfRank {X : Scheme.{u}}
    (E : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (n : ℕ)
    (hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (R := structureSheafRing X.toRingedSpace) E n) (x : X) :
    ∃ (W : X.Opens) (hx : x ∈ W) (a : Fin n → E.val.obj (op W)),
      Function.Bijective fun c : Fin n → ringStalk X.toRingedSpace x =>
        ∑ j, c j • grpGerm X.toRingedSpace E.val x W hx (a j) :=
  DCAG.SheafOfModules.exists_sections_germ_basis_of_nonempty_stalkBasis E x
    (nonempty_stalkBasis_of_isFiniteLocallyFreeOfRank E n hE x)

end AlgebraicGeometry

end
