/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/FlatModuleSheavesAndStalks/FlatIffTorOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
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
public import Mathlib.RingTheory.Radical.NatInt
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
import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
import Preliminaries.ModulesOnSites.Sheaf.SectionwiseShortExact
import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flatness of a sheaf of modules on stalks

Let $\mathcal F$ be a sheaf of modules on a ringed space $X$.  The functor $- \otimes \mathcal F$
preserves monomorphisms if and only if $\mathcal F_x$ is flat over $\mathcal O_{X,x}$ for every $x
\in X$ ([Stacks, Tag 05NE]).

## Main results

* `AlgebraicGeometry.SheafOfModules.preservesMonomorphisms_sheafTensor_flip_iff`: the statement
  above.

## References

* [Stacks Project, Tag 05NE](https://stacks.math.columbia.edu/tag/05NE)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.Modules

variable {X : TopCat.{u}} (O : X.Presheaf CommRingCat.{u}) (z : X)

/-- The stalk at $z$ of the skyscraper at $z$ with value $V$ is $V$. -/
private lemma bijective_stalkMapOfSkyscraperPresheafHom_id (V : ModuleCat.{u} ↑(O.stalk z)) :
    Function.Bijective
      (stalkMapOfSkyscraperPresheafHom O z V _ (𝟙 (skyscraperPresheaf O z V))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (skyscraperPresheaf O z V).presheaf t
    rw [stalkMapOfSkyscraperPresheafHom_germ] at ht
    have : s = 0 := funext fun _ ↦ ht
    rw [this, map_zero]
  · exact ⟨TopCat.Presheaf.germ (skyscraperPresheaf O z V).presheaf ⊤ z trivial fun _ ↦ v,
      stalkMapOfSkyscraperPresheafHom_germ O z V _ _ ⊤ trivial _⟩

/-- The identification of the stalk of the skyscraper with its value is natural. -/
private lemma stalkMapOfSkyscraperPresheafHom_id_naturality {V W : ModuleCat.{u} ↑(O.stalk z)}
    (g : V ⟶ W) :
    (stalkMapOfSkyscraperPresheafHom O z W _ (𝟙 _)).comp
        (stalkLinearMap (z := z) (skyscraperPresheafMap O z g)) =
      g.hom.comp (stalkMapOfSkyscraperPresheafHom O z V _ (𝟙 _)) := by
  refine LinearMap.ext fun t ↦ ?_
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (skyscraperPresheaf O z V).presheaf t
  have h₁ := stalkLinearMap_germ (z := z) (skyscraperPresheafMap O z g) U hU s
  have h₂ := stalkMapOfSkyscraperPresheafHom_germ O z W _ (𝟙 (skyscraperPresheaf O z W)) U hU
    ((skyscraperPresheafMap O z g).app (op U) s)
  have h₃ := stalkMapOfSkyscraperPresheafHom_germ O z V _ (𝟙 (skyscraperPresheaf O z V)) U hU s
  exact ((congrArg (fun t : ↑(TopCat.Presheaf.stalk (skyscraperPresheaf O z W).presheaf z) ↦
    stalkMapOfSkyscraperPresheafHom O z W _ (𝟙 (skyscraperPresheaf O z W)) t) h₁).trans h₂).trans
      (congrArg g.hom h₃).symm

/-- If the stalk map of the morphism of skyscrapers given by $g$ is injective after tensoring with
$M$, then so is $g$. -/
private lemma injective_rTensor_of_injective_rTensor_stalkLinearMap (M : Type u) [AddCommGroup M]
    [Module ↑(O.stalk z) M] {V W : ModuleCat.{u} ↑(O.stalk z)} (g : V ⟶ W)
    (h : Function.Injective
      (LinearMap.rTensor M (stalkLinearMap (z := z) (skyscraperPresheafMap O z g)))) :
    Function.Injective (LinearMap.rTensor M g.hom) := by
  let e (V : ModuleCat.{u} ↑(O.stalk z)) :=
    LinearEquiv.ofBijective _ (bijective_stalkMapOfSkyscraperPresheafHom_id O z V)
  have hg : g.hom = ((e W).toLinearMap.comp
      (stalkLinearMap (z := z) (skyscraperPresheafMap O z g))).comp (e V).symm.toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨t, rfl⟩ := (e V).surjective v
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (stalkMapOfSkyscraperPresheafHom_id_naturality O z g) t).symm
  rw [hg, LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (((e W).rTensor M).injective.comp h).comp ((e V).symm.rTensor M).injective

end DCAG.Modules

namespace AlgebraicGeometry.SheafOfModules

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- A morphism of sheaves of modules is a monomorphism if and only if it is injective on stalks. -/
private lemma mono_iff_injective_stalkMapL
    {M N : _root_.SheafOfModules.{u} (structureSheafRing X)} (f : M ⟶ N) :
    Mono f ↔ ∀ x : X.carrier, Function.Injective (stalkMapL X M.val N.val f.val x) :=
  mono_iff_injective_stalkMap f

/-- The map that a bifunctor gives on a morphism and an identity. -/
private lemma uncurry_map_id {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (T : A ⥤ B ⥤ C) (F : B) {M N : A} (f : M ⟶ N) :
    (Functor.uncurry.obj T).map ((f, 𝟙 F) : (M, F) ⟶ (N, F)) = (T.flip.obj F).map f := by
  simp

/-- On stalks at $x$ the morphism $f \otimes \mathcal F$ is $f_x \otimes \mathcal F_x$. -/
private lemma injective_stalkMapL_sheafTensor_map_app_iff
    (F : _root_.SheafOfModules.{u} (structureSheafRing X))
    {M N : _root_.SheafOfModules.{u} (structureSheafRing X)} (f : M ⟶ N) (x : X.carrier) :
    Function.Injective (stalkMapL X _ _
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).flip.obj F).map f).val x) ↔
      Function.Injective
        (LinearMap.rTensor (grpStalk X F.val x) (stalkMapL X M.val N.val f.val x)) := by
  let T := DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})
  have hid : stalkMapL X F.val F.val (𝟙 F : F ⟶ F).val x = LinearMap.id :=
    LinearMap.ext fun z ↦ by
      obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf z
      exact stalkMapL_germ X _ x U hU s
  let := stalkModule X ((T.obj M).obj F).val x
  let := stalkModule X ((T.obj N).obj F).val x
  have h := tensorStalkIso_natural X x M F N F f (𝟙 F)
  rw [hid, ← LinearMap.rTensor_def] at h
  have h' (z) : tensorStalkIso X x N F (stalkMapL X _ _ ((T.flip.obj F).map f).val x z) =
      LinearMap.rTensor (grpStalk X F.val x) (stalkMapL X M.val N.val f.val x)
        (tensorStalkIso X x M F z) :=
    (congrArg (fun ψ : (T.obj M).obj F ⟶ (T.obj N).obj F ↦
      tensorStalkIso X x N F (stalkMapL X _ _ ψ.val x z)) (uncurry_map_id T F f).symm).trans
        (LinearMap.congr_fun h z).symm
  exact ((tensorStalkIso X x N F).injective.of_comp_iff _).symm.trans
    ((iff_of_eq (congrArg Function.Injective (funext h'))).trans
      (Function.Injective.of_comp_iff' _ (tensorStalkIso X x M F).bijective))

/-- Let $\mathcal F$ be a sheaf of modules on the ringed space $X$.  The functor $- \otimes \mathcal
F$ preserves monomorphisms if and only if $\mathcal F_x$ is flat over $\mathcal O_{X,x}$ for every
$x \in X$. -/
@[ega "0 6.7.2" "partial", ega "IV 2.2.7" "partial", ega "IV 2.2.9" "partial",
  ega "IV 21.5.3" "partial", sga "3 VIB 11.7" "more general", sga "4 V 1.6" "special case",
  sga "4 V 1.6.2" "special case", sga "4 V 1.7.1" "special case", sga "6 I 5.6.2" "special case",
  sga "6 III 3.3" "(i)⇔(ii), special case", sga "6 III 5.2" "(ii), special case"]
theorem preservesMonomorphisms_sheafTensor_flip_iff
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).flip.obj
          F).PreservesMonomorphisms ↔
      ∀ x : X.carrier, Module.Flat (ringStalk X x) (grpStalk X F.val x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun f hf ↦ (mono_iff_injective_stalkMapL _).2 fun x ↦ ?_⟩⟩
  · rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
    intro V W _ _ _ _ g hg
    let S (V : ModuleCat.{u} (ringStalk X x)) : _root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u}
          (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})) :=
      DCAG.Modules.skyscraper X.sheaf x V
    let φ : S (ModuleCat.of _ V) ⟶ S (ModuleCat.of _ W) :=
      ⟨DCAG.Modules.skyscraperPresheafMap X.presheaf x (ModuleCat.ofHom g)⟩
    have : Mono φ := _root_.SheafOfModules.mono_of_sectionwise_injective φ fun U s t hst ↦
      funext fun h ↦ hg (congrFun hst h)
    exact DCAG.Modules.injective_rTensor_of_injective_rTensor_stalkLinearMap X.presheaf x _
      (ModuleCat.ofHom g) <| (injective_stalkMapL_sheafTensor_map_app_iff F φ x).1
        ((mono_iff_injective_stalkMapL _).1 (h.preserves φ) x)
  · have := h x
    exact (injective_stalkMapL_sheafTensor_map_app_iff F f x).2
      (Module.Flat.rTensor_preserves_injective_linearMap _
        ((mono_iff_injective_stalkMapL f).1 hf x))

end AlgebraicGeometry.SheafOfModules

end
