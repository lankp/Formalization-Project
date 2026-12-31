/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/FiniteSingletonFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.CommutativeAlgebra.Localization.UniquePrimeOver
public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Finite morphisms with a fibre of one point

Let `f : X ⟶ Y` be a finite morphism and `x` a point of `X` with `f ⁻¹' {f x} = {x}`.

## Main results

* `AlgebraicGeometry.exists_open_preimage_le`: each neighbourhood of `x` contains the inverse image
  of a neighbourhood of `f x`.
* `AlgebraicGeometry.exists_linearEquiv_stalkPushforward_of_finite_singleton_fiber`: for a
  quasi-coherent module `F`, the map from the stalk of `f_* F` at `f x` to the stalk of `F` at `x`
  is an isomorphism over `𝒪_{Y, f x}`.
* `AlgebraicGeometry.stalk_isomorphic_pushforward_of_finite_singleton_fiber`: the same in
  `ModuleCat`.

## References

* [Stacks Project, Tag 05B8](https://stacks.math.columbia.edu/tag/05B8)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped DCAG.ModuleStalk
open DCAG.ModuleStalk (germ_smul)
universe u

namespace AlgebraicGeometry

/-- Let `f` be finite with fibre `{x}` over `y`.  Then each open neighbourhood of `x` contains the
inverse image of an open neighbourhood of `y`. -/
@[stacks 05B8 "inverse_image_neighbourhoods"]
lemma exists_open_preimage_le {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (y : Y) (hxy : f x = y) (hfiber : f ⁻¹' {y} = {x})
    (U : X.Opens) (hxU : x ∈ U) :
    ∃ V : Y.Opens, y ∈ V ∧ f ⁻¹ᵁ V ≤ U := by
  subst hxy
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp <| f.isClosedMap.comap_nhds_le
    (by rw [hfiber, nhdsSet_singleton]; exact U.isOpen.mem_nhds hxU)
  obtain ⟨W, hWV, hW, hyW⟩ := mem_nhds_iff.mp hV
  exact ⟨⟨W, hW⟩, hyW, fun z hz ↦ hVU (hWV hz)⟩

section PushforwardStalk

/-- Let `f` be finite with fibre `{x}` over `f x`.  Then the map from the stalk at `f x` of the
direct image of a presheaf to the stalk at `x` is an isomorphism. -/
private lemma stalkPushforward_iso_of_finite_singleton_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (hfiber : f ⁻¹' ({f x} : Set Y) = {x})
    (G : TopCat.Presheaf Ab X) :
    IsIso (G.stalkPushforward Ab f.base x) := by
  let H := OpenNhds.map f.base x
  have : H.Initial := by
    rw [Functor.initial_iff_of_isCofiltered]
    constructor
    · intro U
      obtain ⟨V, hyV, hVU⟩ :=
        exists_open_preimage_le f x (f x) rfl hfiber U.1 U.2
      exact ⟨⟨V, hyV⟩, ⟨homOfLE hVU⟩⟩
    · intro d c s s'
      exact ⟨c, 𝟙 _, Subsingleton.elim _ _⟩
  let : H.op.Final := Functor.final_op_of_initial H
  convert! (Functor.Final.colimitIso H.op
    ((OpenNhds.inclusion x).op ⋙ G)).isIso_hom
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦
    (TopCat.Presheaf.stalkPushforward_germ _ f.base G _ x hU).trans ?_
  symm
  exact Limits.colimit.ι_pre ((OpenNhds.inclusion x).op ⋙ G) H.op _

/-- The map from the stalk of `f_* F` at `f x` to the stalk of `F` at `x` maps the germ of a section
over `W` to its germ as a section of `F` over the inverse image of `W`. -/
private lemma germ_stalkPushforward_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules)
    (x : X) (W : Y.Opens) (hW : f x ∈ W)
    (s : Γ((Scheme.Modules.pushforward f).obj F, W)) :
    ConcreteCategory.hom (TopCat.Presheaf.stalkPushforward Ab f.base F.presheaf x)
        (((Scheme.Modules.pushforward f).obj F).presheaf.germ W (f x) hW s) =
      F.presheaf.germ (f ⁻¹ᵁ W) x hW s :=
  ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ Ab f.base F.presheaf W x hW) s

/-- A scalar and an element of the stalk of a module are germs of sections on one open
neighbourhood. -/
private lemma exists_germ_eq_and_germ_eq {Y : Scheme.{u}} (G : Y.Modules) (y : Y)
    (m : Y.presheaf.stalk y) (z : G.presheaf.stalk y) :
    ∃ (W : Y.Opens) (hW : y ∈ W) (r : Γ(Y, W)) (t : Γ(G, W)),
      Y.presheaf.germ W y hW r = m ∧ G.presheaf.germ W y hW t = z := by
  obtain ⟨U₁, hU₁, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf m
  obtain ⟨U₂, hU₂, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf z
  exact ⟨U₁ ⊓ U₂, ⟨hU₁, hU₂⟩, Y.presheaf.map (homOfLE inf_le_left).op r,
    G.presheaf.map (homOfLE inf_le_right).op t,
    TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE inf_le_left) y ⟨hU₁, hU₂⟩ r,
    TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE inf_le_right) y ⟨hU₁, hU₂⟩ t⟩

/-- The map from the stalk of `f_* F` at `f x` to the stalk of `F` at `x` is linear over `𝒪_{Y, f
x}`. -/
private lemma stalkPushforward_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules) (x : X) :
    letI : Module ↑(Y.presheaf.stalk (f x)) ↑(F.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    ∀ (m : ↑(Y.presheaf.stalk (f x)))
      (z : ↑(((Scheme.Modules.pushforward f).obj F).presheaf.stalk (f x))),
      ConcreteCategory.hom (TopCat.Presheaf.stalkPushforward Ab f.base F.presheaf x) (m • z) =
        m • ConcreteCategory.hom
          (TopCat.Presheaf.stalkPushforward Ab f.base F.presheaf x) z := by
  let : Module ↑(Y.presheaf.stalk (f x)) ↑(F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  intro m z
  obtain ⟨W, hW, r, t, rfl, rfl⟩ :=
    exists_germ_eq_and_germ_eq ((Scheme.Modules.pushforward f).obj F) (f x) m z
  have hWX : x ∈ f ⁻¹ᵁ W := hW
  have h₁ : Y.presheaf.germ W (f x) hW r •
      ((Scheme.Modules.pushforward f).obj F).presheaf.germ W (f x) hW t =
        ((Scheme.Modules.pushforward f).obj F).presheaf.germ W (f x) hW (r • t) :=
    (germ_smul ((Scheme.Modules.pushforward f).obj F) (f x) W hW r t).symm
  rw [h₁, germ_stalkPushforward_apply, germ_stalkPushforward_apply]
  change F.presheaf.germ (f ⁻¹ᵁ W) x hWX (r • t) =
    (f.stalkMap x).hom (Y.presheaf.germ W (f x) hW r) • F.presheaf.germ (f ⁻¹ᵁ W) x hWX t
  rw [Scheme.Hom.germ_stalkMap_apply f W x hW r]
  exact germ_smul F x (f ⁻¹ᵁ W) hWX (f.app W r) t

/-- Let `f : X ⟶ Y` be finite with `f ⁻¹' {f x} = {x}`, and let `F` be a quasi-coherent
`𝒪_X`-module.  Then the map from the stalk of `f_* F` at `f x` to the stalk of `F` at `x` is an
isomorphism of `𝒪_{Y, f x}`-modules. -/
@[stacks 05B8 "pushforward_stalk"]
theorem exists_linearEquiv_stalkPushforward_of_finite_singleton_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (hfiber : f ⁻¹' ({f x} : Set Y) = {x})
    (F : X.Modules) [F.IsQuasicoherent] :
    letI : Module (X.presheaf.stalk x)
        ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    letI : Module (Y.presheaf.stalk (f x))
        ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
      Module.compHom _ (f.stalkMap x).hom
    letI : Module (Y.presheaf.stalk (f x))
        ↑(TopCat.Presheaf.stalk
          ((Scheme.Modules.pushforward f).obj F).val.presheaf (f x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := Y.presheaf) ((Scheme.Modules.pushforward f).obj F).val (f x)
    ∃ e : ↑(TopCat.Presheaf.stalk
          ((Scheme.Modules.pushforward f).obj F).val.presheaf (f x)) ≃ₗ[Y.presheaf.stalk (f x)]
        ↑(TopCat.Presheaf.stalk F.val.presheaf x),
      ⇑e = ConcreteCategory.hom
        (TopCat.Presheaf.stalkPushforward Ab f.base F.val.presheaf x) := by
  let : Module ↑(Y.presheaf.stalk (f x)) ↑(F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  have := stalkPushforward_iso_of_finite_singleton_fiber f x hfiber F.presheaf
  let e := asIso (TopCat.Presheaf.stalkPushforward Ab f.base F.presheaf x)
  let lin : ↑(((Scheme.Modules.pushforward f).obj F).presheaf.stalk (f x)) →ₗ[
        Y.presheaf.stalk (f x)] ↑(F.presheaf.stalk x) :=
    { toFun := ConcreteCategory.hom e.hom
      map_add' := map_add (ConcreteCategory.hom e.hom)
      map_smul' := stalkPushforward_smul f F x }
  exact ⟨LinearEquiv.ofBijective lin (ConcreteCategory.bijective_of_isIso e.hom), rfl⟩

/-- Let `f : X ⟶ Y` be finite with `f ⁻¹' {f x} = {x}`, and let `F` be a quasi-coherent
`𝒪_X`-module.  Then the stalk of `F` at `x` and the stalk of `f_* F` at `f x` are isomorphic `𝒪_{Y,
f x}`-modules. -/
theorem stalk_isomorphic_pushforward_of_finite_singleton_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (hfiber : f ⁻¹' ({f x} : Set Y) = {x})
    (F : X.Modules) [F.IsQuasicoherent] :
    letI : Module (X.presheaf.stalk x)
        ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    letI : Module (Y.presheaf.stalk (f x))
        ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
      Module.compHom _ (f.stalkMap x).hom
    letI : Module (Y.presheaf.stalk (f x))
        ↑(TopCat.Presheaf.stalk
          ((Scheme.Modules.pushforward f).obj F).val.presheaf (f x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := Y.presheaf) ((Scheme.Modules.pushforward f).obj F).val (f x)
    Nonempty
      (ModuleCat.of (Y.presheaf.stalk (f x))
          ↑(TopCat.Presheaf.stalk F.val.presheaf x) ≅
        ModuleCat.of (Y.presheaf.stalk (f x))
          ↑(TopCat.Presheaf.stalk
            ((Scheme.Modules.pushforward f).obj F).val.presheaf (f x))) := by
  obtain ⟨e, -⟩ := exists_linearEquiv_stalkPushforward_of_finite_singleton_fiber f x hfiber F
  exact ⟨e.symm.toModuleIso⟩

end PushforwardStalk

end AlgebraicGeometry
