/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/ReducedFiniteLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.CurveTensorEuler.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.SheavesOfModules.FiniteType
public import SchemeTheory.Schemes.Affine.Functoriality
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Finite locally free sheaves on reduced schemes

On a reduced scheme, a quasi-coherent sheaf is finite locally free if and only if
it is of finite type and its residue-field fibre rank is locally constant.

## Main results

* `DCAG.FiniteLocallyFree.Reduced.fiberRank_restrict`: the fibre rank is unchanged by
  restriction along an open immersion. Reducedness plays no part in it; it is here because the
  semilinear transport of the residue-field fibre it is proved by is built here.

## Implementation notes

The equivalence here identifies condition (4) of Tag 05P2 with condition (6)
of this tag. Together with the five-condition equivalence of Tag 05P2, it gives
the full six-condition equivalence in the source. The fibre rank is natural-number
valued; finite type makes this equivalent to the source's integer-valued rank.

## References

* [Stacks Project, Tag 0FWH](https://stacks.math.columbia.edu/tag/0FWH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry
open CategoryTheory Opposite
open DCAG.FiniteLocallyFree
open AlgebraicGeometry.Scheme.Modules (fiberRank)
open scoped TensorProduct

universe u

namespace DCAG.FiniteLocallyFree.Reduced

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private lemma stalkMap_germ_appIso_inv {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) :
    f.stalkMap x (Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ((f.appIso U).inv r)) =
      X.presheaf.germ U x hx r := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  change (X.presheaf.germ _ x _).hom ((f.app (f ''ᵁ U)).hom ((f.appIso U).inv.hom r)) = _
  have hcomp := congrArg (fun g : Γ(X, U) ⟶ Γ(X, f ⁻¹ᵁ f ''ᵁ U) => g.hom r)
    (Scheme.Hom.appIso_inv_app f U)
  dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomp
  change (X.presheaf.germ _ x _).hom _ = _
  rw [hcomp]
  simpa using X.presheaf.germ_res_apply (eqToHom (f.preimage_image_eq U)) x
    (by simpa using hx) r

/-- A stalk of the structure sheaf and a stalk of a module are represented by germs of sections
over a common open neighbourhood. -/
private lemma exists_germ_eq_pair {X : Scheme.{u}} (F : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (m : F.presheaf.stalk x) :
    ∃ (V : X.Opens) (hxV : x ∈ V) (a : Γ(X, V)) (b : Γ(F, V)),
      r = X.presheaf.germ V x hxV a ∧ m = F.presheaf.germ V x hxV b := by
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hxV, b, rfl⟩ := F.presheaf.exists_le_germ_eq m hxU
  exact ⟨V, hxV, X.presheaf.map (homOfLE hVU).op a, b,
    (X.presheaf.germ_res_apply (homOfLE hVU) x hxV a).symm, rfl⟩

private lemma restrictStalk_smul {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (F : Y.Modules) (x : X) :
    letI : Module (X.presheaf.stalk x) ((F.restrict f).presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (F.restrict f).val x
    letI : Module (Y.presheaf.stalk (f x)) (F.presheaf.stalk (f x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val (f x)
    let e : (F.restrict f).presheaf.stalk x →+ F.presheaf.stalk (f x) :=
      ((Scheme.Modules.restrictStalkNatIso f x).hom.app F).hom
    ∀ (r : X.presheaf.stalk x) (m : (F.restrict f).presheaf.stalk x),
      e (r • m) = (inv (f.stalkMap x)).hom r • e m := by
  let : Module (X.presheaf.stalk x) ((F.restrict f).presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (F.restrict f).val x
  let : Module (Y.presheaf.stalk (f x)) (F.presheaf.stalk (f x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val (f x)
  let e : (F.restrict f).presheaf.stalk x →+ F.presheaf.stalk (f x) :=
    ((Scheme.Modules.restrictStalkNatIso f x).hom.app F).hom
  change ∀ r m, e (r • m) = (inv (f.stalkMap x)).hom r • e m
  intro r m
  obtain ⟨V, hxV, a', b, rfl, rfl⟩ := exists_germ_eq_pair (F.restrict f) x r m
  have hsmul : (F.restrict f).presheaf.germ V x hxV (a' • b) =
      X.presheaf.germ V x hxV a' • (F.restrict f).presheaf.germ V x hxV b :=
    PresheafOfModules.germ_smul (R := X.presheaf) (F.restrict f).val x V hxV a' b
  rw [← hsmul]
  have hring := stalkMap_germ_appIso_inv f x V hxV a'
  have hinv : (inv (f.stalkMap x)) (X.presheaf.germ V x hxV a') =
      Y.presheaf.germ (f ''ᵁ V) (f x) (by simpa) ((f.appIso V).inv a') := by
    rw [← hring, ← CommRingCat.comp_apply, IsIso.hom_inv_id]
    rfl
  rw [hinv]
  have hmod (s : (F.restrict f).val.obj (op V)) :
      e ((F.restrict f).presheaf.germ V x hxV s) =
      F.presheaf.germ (f ''ᵁ V) (f x) (by simpa) s :=
    congrArg (fun g => g s) (Scheme.Modules.germ_restrictStalkNatIso_hom_app f x F hxV)
  exact (hmod _).trans ((PresheafOfModules.germ_smul (R := Y.presheaf) F.val (f x) (f ''ᵁ V)
    (by simpa) ((f.appIso V).inv a') b).trans (congrArg _ (hmod b).symm))

private noncomputable def restrictStalkEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (F : Y.Modules) (x : X) :
    letI : Module (X.presheaf.stalk x) ((F.restrict f).presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (F.restrict f).val x
    letI : Module (Y.presheaf.stalk (f x)) (F.presheaf.stalk (f x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val (f x)
    let ringEquiv : X.presheaf.stalk x ≃+* Y.presheaf.stalk (f x) :=
      (asIso (f.stalkMap x)).symm.commRingCatIsoToRingEquiv
    LinearEquiv (↑ringEquiv : X.presheaf.stalk x →+* Y.presheaf.stalk (f x))
      (σ' := (↑ringEquiv.symm : Y.presheaf.stalk (f x) →+* X.presheaf.stalk x))
      ((F.restrict f).presheaf.stalk x) (F.presheaf.stalk (f x)) := by
  let : Module (X.presheaf.stalk x) ((F.restrict f).presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (F.restrict f).val x
  let : Module (Y.presheaf.stalk (f x)) (F.presheaf.stalk (f x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val (f x)
  let ringEquiv : X.presheaf.stalk x ≃+* Y.presheaf.stalk (f x) :=
    (asIso (f.stalkMap x)).symm.commRingCatIsoToRingEquiv
  let linearMap : (F.restrict f).presheaf.stalk x
      →ₛₗ[(↑ringEquiv : X.presheaf.stalk x →+* Y.presheaf.stalk (f x))]
      F.presheaf.stalk (f x) := {
    __ := ((Scheme.Modules.restrictStalkNatIso f x).hom.app F).hom
    map_smul' := restrictStalk_smul f F x }
  exact LinearEquiv.ofBijective linearMap
    (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.restrictStalkNatIso f x).hom.app F))

private lemma finrank_tensorProduct_congr
    {R S K L M N : Type*} [CommRing R] [CommRing S] [Field K] [Field L]
    [AddCommGroup M] [AddCommGroup N] [Algebra R K] [Algebra S L]
    [Module R M] [Module S N] (ringEquiv : R ≃+* S) (fieldEquiv : K ≃+* L)
    (moduleEquiv : LinearEquiv (↑ringEquiv : R →+* S)
      (σ' := (↑ringEquiv.symm : S →+* R)) M N)
    (commutes : ∀ scalar, fieldEquiv (algebraMap R K scalar) =
      algebraMap S L (ringEquiv scalar)) :
    Module.finrank K (K ⊗[R] M) = Module.finrank L (L ⊗[S] N) := by
  let fieldLinearMap : K →ₛₗ[(↑ringEquiv : R →+* S)] L := {
    __ := fieldEquiv.toAddEquiv.toAddMonoidHom
    map_smul' := by
      intro scalar element
      change fieldEquiv (scalar • element) = ringEquiv scalar • fieldEquiv element
      simp only [Algebra.smul_def, map_mul, commutes] }
  let fieldLinearEquiv : LinearEquiv (↑ringEquiv : R →+* S)
      (σ' := (↑ringEquiv.symm : S →+* R)) K L :=
    LinearEquiv.ofBijective fieldLinearMap fieldEquiv.bijective
  let tensorEquiv := TensorProduct.congr fieldLinearEquiv moduleEquiv
  have semilinear (scalar : K) (element : K ⊗[R] M) :
      tensorEquiv (scalar • element) = fieldEquiv scalar • tensorEquiv element := by
    induction element using TensorProduct.inductionOn with
    | tmul left right =>
      simp only [TensorProduct.smul_tmul']
      exact congrArg (fun element : L => element ⊗ₜ[S] moduleEquiv right)
        (fieldEquiv.map_mul scalar left)
    | add left right left_eq right_eq =>
      simp only [smul_add, map_add, left_eq, right_eq]
  have rank_eq := lift_rank_eq_of_equiv_equiv fieldEquiv tensorEquiv.toAddEquiv
    fieldEquiv.bijective semilinear
  simpa only [Cardinal.toNat_lift, Module.finrank] using congrArg Cardinal.toNat rank_eq

/-- **The fibre rank is unchanged by restriction along an open immersion.**  An open immersion
identifies the local ring at `x` with the local ring at `f x`, hence the two residue fields, and
carries the stalk of `ℱ|_X` at `x` to the stalk of `ℱ` at `f x` semilinearly along that
identification; a semilinear equivalence of that shape preserves the dimension of the
residue-field fibre. -/
lemma fiberRank_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (F : Y.Modules) (x : X) :
    fiberRank (F.restrict f) x = fiberRank F (f x) := by
  let : Module (X.presheaf.stalk x) ((F.restrict f).presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (F.restrict f).val x
  let : Module (Y.presheaf.stalk (f x)) (F.presheaf.stalk (f x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val (f x)
  let : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
  let : Algebra (Y.presheaf.stalk (f x)) (Y.residueField (f x)) :=
    (Y.residue (f x)).hom.toAlgebra
  let ringEquiv : X.presheaf.stalk x ≃+* Y.presheaf.stalk (f x) :=
    (asIso (f.stalkMap x)).symm.commRingCatIsoToRingEquiv
  let fieldEquiv := IsLocalRing.ResidueField.mapEquiv ringEquiv
  exact finrank_tensorProduct_congr ringEquiv fieldEquiv (restrictStalkEquiv f F x)
    fun scalar => IsLocalRing.ResidueField.map_residue
      (↑ringEquiv : X.presheaf.stalk x →+* Y.presheaf.stalk (f x)) scalar

end DCAG.FiniteLocallyFree.Reduced
