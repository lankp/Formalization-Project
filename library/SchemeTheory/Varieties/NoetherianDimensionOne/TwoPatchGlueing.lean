/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NoetherianDimensionOne/GloballyGenerated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a part of that file; names of
modules; proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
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
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Stalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialize.Basic
public import Preliminaries.SheavesOnSpaces.Glueing.AlgebraicStructure

/-!
# Invertible modules glued from two copies of the structure sheaf

Let `U` and `V` be open subsets of a scheme `X` with `U ⊔ V = ⊤` and let `f ∈ Γ(X, U)` and
`g ∈ Γ(X, V)` be inverse to one another on `U ⊓ V`. The structure sheaves of `U` and `V` are glued
along multiplication by `f` to an invertible module on `X`, with global sections `(1, g)` and
`(f, 1)` that generate it. If the germ of `g` at each point outside `U` lies in the maximal ideal,
then `U` is the nonvanishing open of `(1, g)`.

## Main definitions

* `AlgebraicGeometry.NoetherianDimensionOne.twoOpenModuleGlueSheaf`: the module glued from two
  copies of a sheaf of commutative rings along multiplication by a unit.

## Main results

* `AlgebraicGeometry.NoetherianDimensionOne.exists_isInvertible_of_inverse_sections`: an open `U` as
  above is the nonvanishing open of a section of a globally generated invertible module.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TopCat

universe u

namespace AlgebraicGeometry.NoetherianDimensionOne

/-- The index set of a cover by two open subsets. -/
inductive TwoPatch : Type u
  | first
  | second

variable {X : Scheme.{u}} (O : TopCat.Sheaf RingCat.{u} X.toPresheafedSpace) (U V : X.Opens)

/-- The family of open subsets with members `U` and `V`. -/
def twoOpenCover : TwoPatch → X.Opens
  | .first => U
  | .second => V

/-! ### The glued module -/

variable {U V} in
/-- Restriction of sections of a sheaf of rings along an inclusion of open subsets, as a ring
homomorphism. -/
def twoOpenRestriction (h : U ≤ V) : (O.obj.obj (op V) : Type u) →+* (O.obj.obj (op U) : Type u) :=
  (O.obj.map (homOfLE h).op).hom

/-- Restricting twice is restricting along the composite inclusion. -/
lemma twoOpenRestriction_restriction {V W Z : X.Opens} (hVW : W ≤ V) (hZW : Z ≤ W)
    (x : (O.obj.obj (op V) : Type u)) :
    twoOpenRestriction O hZW (twoOpenRestriction O hVW x) =
      twoOpenRestriction O (hZW.trans hVW) x := by
  have h : O.obj.map (homOfLE (hZW.trans hVW)).op =
      O.obj.map (homOfLE hVW).op ≫ O.obj.map (homOfLE hZW).op := O.obj.map_comp _ _
  exact (congrArg (fun f ↦ f.hom x) h).symm

/-- Restriction along `W ≤ W` is the identity. -/
lemma twoOpenRestriction_refl {W : X.Opens} (x : (O.obj.obj (op W) : Type u)) :
    twoOpenRestriction O le_rfl x = x :=
  congrArg (fun f ↦ f.hom x) (O.obj.map_id (op W))

/-- The additive groups of sections of a sheaf of rings over the open subsets of `W`, as a local
presheaf of abelian groups. -/
def twoOpenAddLocalPresheaf (W : X.Opens) :
    TopCat.Sheaf.AddLocalPresheaf X.toPresheafedSpace W where
  obj Z _ := AddCommGrpCat.of (O.obj.obj (op Z) : Type u)
  map h := AddCommGrpCat.ofHom (twoOpenRestriction O h).toAddMonoidHom
  map_id := AddCommGrpCat.hom_ext (AddMonoidHom.ext (twoOpenRestriction_refl O))
  map_map h₁ h₂ := AddCommGrpCat.hom_ext
    (AddMonoidHom.ext (twoOpenRestriction_restriction O h₁ h₂))

/-- The local presheaf of additive groups of sections of a sheaf of rings is a sheaf. -/
lemma twoOpenAddLocalPresheaf_isSheaf (W : X.Opens) :
    (twoOpenAddLocalPresheaf O W).toLocalPresheaf.IsSheaf :=
  TopCat.Presheaf.isSheaf_toLocalPresheaf
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp
      (CategoryTheory.forget RingCat) O.obj).mp O.property) W

variable (a : (O.obj.obj (op (U ⊓ V)) : Type u)ˣ)

/-- The transition units on an open subset `W` of two patches: the restriction of `a⁻¹` from the
first patch to the second, the restriction of `a` from the second to the first, and `1` from a patch
to itself. -/
def twoOpenTransUnit {W : X.Opens} : ∀ i j : TwoPatch, W ≤ twoOpenCover U V i →
    W ≤ twoOpenCover U V j → (O.obj.obj (op W) : Type u)ˣ
  | .first, .second, hi, hj =>
    (Units.map (twoOpenRestriction O (le_inf (show W ≤ U from hi) hj)).toMonoidHom a)⁻¹
  | .second, .first, hi, hj =>
    Units.map (twoOpenRestriction O (le_inf (show W ≤ U from hj) hi)).toMonoidHom a
  | .first, .first, _, _ => 1
  | .second, .second, _, _ => 1

/-- The transition units are compatible with restriction. -/
lemma twoOpenRestriction_transUnit (i j : TwoPatch) {W Z : X.Opens}
    (hi : W ≤ twoOpenCover U V i) (hj : W ≤ twoOpenCover U V j) (h : Z ≤ W) :
    twoOpenRestriction O h (twoOpenTransUnit O U V a i j hi hj) =
      twoOpenTransUnit O U V a i j (h.trans hi) (h.trans hj) := by
  cases i <;> cases j
  · exact map_one _
  · exact twoOpenRestriction_restriction O _ h a⁻¹.val
  · exact twoOpenRestriction_restriction O _ h a.val
  · exact map_one _

/-- The transition units satisfy the cocycle condition. -/
lemma twoOpenTransUnit_mul (i j k : TwoPatch) {W : X.Opens} (hi : W ≤ twoOpenCover U V i)
    (hj : W ≤ twoOpenCover U V j) (hk : W ≤ twoOpenCover U V k) :
    twoOpenTransUnit O U V a j k hj hk * twoOpenTransUnit O U V a i j hi hj =
      twoOpenTransUnit O U V a i k hi hk := by
  cases i <;> cases j <;> cases k
  exacts [one_mul _, mul_one _, mul_inv_cancel _, one_mul _, one_mul _, inv_mul_cancel _,
    mul_one _, one_mul _]

/-- The glueing datum for the two copies of `O` over `U` and `V` compared by multiplication by
`a` on `U ⊓ V`. -/
def twoOpenAddGlueData :
    TopCat.Sheaf.AddGlueData X.toPresheafedSpace (twoOpenCover U V) where
  sheaf i := twoOpenAddLocalPresheaf O (twoOpenCover U V i)
  isSheaf i := twoOpenAddLocalPresheaf_isSheaf O (twoOpenCover U V i)
  trans i j {W} hi hj := AddEquiv.toAddCommGrpIso
    (X := AddCommGrpCat.of (O.obj.obj (op W) : Type u))
    (Y := AddCommGrpCat.of (O.obj.obj (op W) : Type u))
    (AddAut.mulLeft (twoOpenTransUnit O U V a i j hi hj))
  trans_map i j {W Z} hi hj h := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    change (O.obj.obj (op W) : Type u) at x
    change (twoOpenTransUnit O U V a i j (h.trans hi) (h.trans hj) : (O.obj.obj (op Z) : Type u)) *
      twoOpenRestriction O h x = twoOpenRestriction O h (twoOpenTransUnit O U V a i j hi hj * x)
    rw [map_mul, twoOpenRestriction_transUnit]
  trans_trans i j k {W} hi hj hk := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    change (O.obj.obj (op W) : Type u) at x
    change (twoOpenTransUnit O U V a j k hj hk : (O.obj.obj (op W) : Type u)) *
      (twoOpenTransUnit O U V a i j hi hj * x) = twoOpenTransUnit O U V a i k hi hk * x
    rw [← mul_assoc, ← Units.val_mul, twoOpenTransUnit_mul]

/-- The sections over the sets `W ⊓ U` and `W ⊓ V` form a module over the sections over `W`. -/
instance twoOpenAmbientModule (W : X.Opens) : Module (O.obj.obj (op W) : Type u)
    (∀ i : TwoPatch, (O.obj.obj (op (W ⊓ twoOpenCover U V i)) : Type u)) :=
  let _ (i : TwoPatch) : Module (O.obj.obj (op W) : Type u)
      (O.obj.obj (op (W ⊓ twoOpenCover U V i)) : Type u) :=
    Module.compHom _ (twoOpenRestriction O (inf_le_left : W ⊓ twoOpenCover U V i ≤ W))
  inferInstance

variable (hcomm : ∀ (W : X.Opens) (x y : (O.obj.obj (op W) : Type u)), x * y = y * x)

/-- The sections over `W` of the glued module: the pairs of sections over `W ⊓ U` and `W ⊓ V` that
correspond to one another under multiplication by `a`. -/
def twoOpenModuleSectionsSubmodule (W : X.Opens) :
    Submodule (O.obj.obj (op W) : Type u)
      (∀ i : TwoPatch, (O.obj.obj (op (W ⊓ twoOpenCover U V i)) : Type u)) where
  carrier := ((twoOpenAddGlueData O U V a).sectionsAddSubgroup W).carrier
  zero_mem' := ((twoOpenAddGlueData O U V a).sectionsAddSubgroup W).zero_mem
  add_mem' := ((twoOpenAddGlueData O U V a).sectionsAddSubgroup W).add_mem
  smul_mem' r s hs i j := by
    let Z := W ⊓ twoOpenCover U V i ⊓ (W ⊓ twoOpenCover U V j)
    let b := twoOpenTransUnit O U V a i j (W := Z)
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    have h : b * twoOpenRestriction O (inf_le_left : Z ≤ _) (s i) =
        twoOpenRestriction O (inf_le_right : Z ≤ _) (s j) := hs i j
    change b * twoOpenRestriction O (inf_le_left : Z ≤ _)
        (twoOpenRestriction O inf_le_left r * s i) =
      twoOpenRestriction O (inf_le_right : Z ≤ _) (twoOpenRestriction O inf_le_left r * s j)
    rw [map_mul, map_mul, twoOpenRestriction_restriction, twoOpenRestriction_restriction, ← h,
      ← mul_assoc, hcomm Z b, mul_assoc]

/-- The presheaf of modules glued from two copies of `O` along multiplication by `a`. -/
noncomputable def twoOpenModuleGluePresheaf : PresheafOfModules O.obj :=
  let _ (W : (X.Opens)ᵒᵖ) :
      Module (O.obj.obj W) ((twoOpenAddGlueData O U V a).gluedAddPresheaf.obj W) :=
    (twoOpenModuleSectionsSubmodule O U V a hcomm W.unop).module
  PresheafOfModules.ofPresheaf (twoOpenAddGlueData O U V a).gluedAddPresheaf fun W Z f r s ↦ by
    change twoOpenModuleSectionsSubmodule O U V a hcomm W.unop at s
    refine Subtype.ext (funext fun i ↦ ?_)
    change twoOpenRestriction O (inf_le_inf_right (twoOpenCover U V i) f.unop.le)
        (twoOpenRestriction O inf_le_left r * s.1 i) =
      twoOpenRestriction O inf_le_left (twoOpenRestriction O f.unop.le r) *
        twoOpenRestriction O (inf_le_inf_right (twoOpenCover U V i) f.unop.le) (s.1 i)
    rw [map_mul, twoOpenRestriction_restriction, twoOpenRestriction_restriction]

/-- The sheaf of modules glued from two copies of `O` along multiplication by `a`. -/
noncomputable def twoOpenModuleGlueSheaf : SheafOfModules.{u} O where
  val := twoOpenModuleGluePresheaf O U V a hcomm
  isSheaf := (twoOpenAddGlueData O U V a).gluedAddPresheaf_isSheaf

/-- Over an open subset of a patch, the sections of the glued module are the sections of `O`. -/
private noncomputable def twoOpenModuleSectionsLinearEquiv
    (i : TwoPatch) {W : X.Opens} (hW : W ≤ twoOpenCover U V i) :
    (twoOpenModuleGlueSheaf O U V a hcomm).val.obj (op W) ≃ₗ[O.obj.obj (op W)]
      (O.obj.obj (op W)) where
  __ := (twoOpenAddGlueData O U V a).toGlueData.sectionsEquiv i hW
  map_add' s t := map_add (twoOpenRestriction O (le_inf le_rfl hW)) (s.1 i) (t.1 i)
  map_smul' r s := by
    change twoOpenModuleSectionsSubmodule O U V a hcomm W at s
    change twoOpenRestriction O (le_inf le_rfl hW) (twoOpenRestriction O inf_le_left r * s.1 i) =
      r * twoOpenRestriction O (le_inf le_rfl hW) (s.1 i)
    rw [map_mul, twoOpenRestriction_restriction, twoOpenRestriction_refl]

/-- The isomorphism of the glued module with `O` over a patch. -/
private noncomputable def twoOpenModuleOverIso (i : TwoPatch) :
    (twoOpenModuleGlueSheaf O U V a hcomm).over (twoOpenCover U V i) ≅
      SheafOfModules.unit (O.over (twoOpenCover U V i)) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W ↦
      (twoOpenModuleSectionsLinearEquiv O U V a hcomm i W.unop.hom.le).toModuleIso) (by
      intro W W' f
      ext z
      exact (twoOpenAddGlueData O U V a).toGlueData.sectionsEquiv_map i
        W.unop.hom.le f.unop.left.le z))

/-! ### Global sections of the glued module -/

/-- The pair of sections over the two patches with prescribed values. -/
def twoOpenValues (x : O.obj.obj (op U)) (y : O.obj.obj (op V)) :
    ∀ i, (O.obj.obj (op (twoOpenCover U V i)) : Type u)
  | .first => x
  | .second => y

variable {x : O.obj.obj (op U)} {y : O.obj.obj (op V)}
  (h : twoOpenRestriction O inf_le_left x =
    (a : O.obj.obj (op (U ⊓ V))) * twoOpenRestriction O inf_le_right y)

include h in
/-- If `x = a * y` on `U ⊓ V`, then the transition units take the pair `(x, y)` to itself. -/
private lemma twoOpenValues_compatible (i j : TwoPatch) {W : X.Opens}
    (hi : W ≤ twoOpenCover U V i) (hj : W ≤ twoOpenCover U V j) :
    twoOpenTransUnit O U V a i j hi hj * twoOpenRestriction O hi (twoOpenValues O U V x y i) =
      twoOpenRestriction O hj (twoOpenValues O U V x y j) := by
  have hres (hU : W ≤ U) (hV : W ≤ V) : twoOpenRestriction O hU x =
      Units.map (twoOpenRestriction O (le_inf hU hV)).toMonoidHom a *
        twoOpenRestriction O hV y := by
    have := congrArg (twoOpenRestriction O (le_inf hU hV)) h
    rwa [map_mul, twoOpenRestriction_restriction, twoOpenRestriction_restriction] at this
  cases i <;> cases j
  · exact one_mul _
  · exact (Units.inv_mul_eq_iff_eq_mul _).mpr (hres hi hj)
  · exact (hres hj hi).symm
  · exact one_mul _

/-- The global section `(x, y)` of the glued module, where `x = a * y` on `U ⊓ V`. -/
private noncomputable def twoOpenModuleSection :
    (twoOpenModuleGlueSheaf O U V a hcomm).sections :=
  PresheafOfModules.sectionsMk (M := (twoOpenModuleGlueSheaf O U V a hcomm).val)
    (fun W ↦ ⟨fun i ↦ twoOpenRestriction O inf_le_right (twoOpenValues O U V x y i), fun i j ↦ by
      have hi := twoOpenRestriction_restriction O (inf_le_right : W.unop ⊓ twoOpenCover U V i ≤ _)
        (inf_le_left : _ ⊓ (W.unop ⊓ twoOpenCover U V j) ≤ _) (twoOpenValues O U V x y i)
      have hj := twoOpenRestriction_restriction O (inf_le_right : W.unop ⊓ twoOpenCover U V j ≤ _)
        (inf_le_right : (W.unop ⊓ twoOpenCover U V i) ⊓ _ ≤ _) (twoOpenValues O U V x y j)
      exact (congrArg _ hi).trans ((twoOpenValues_compatible O U V a h i j _ _).trans hj.symm)⟩)
    fun W Z f ↦ Subtype.ext (funext fun i ↦ twoOpenRestriction_restriction O inf_le_right
      (inf_le_inf_right (twoOpenCover U V i) f.unop.le) _)

/-- Over an open subset of a patch, the section `(x, y)` corresponds to the restriction of `x` or
`y`. -/
private lemma twoOpenModuleSectionsLinearEquiv_section (i : TwoPatch) {W : X.Opens}
    (hW : W ≤ twoOpenCover U V i) :
    twoOpenModuleSectionsLinearEquiv O U V a hcomm i hW
        ((twoOpenModuleSection O U V a hcomm h).eval (op W)) =
      twoOpenRestriction O hW (twoOpenValues O U V x y i) :=
  twoOpenRestriction_restriction O inf_le_right (le_inf le_rfl hW) _

/-- If a component of `(x, y)` is `1`, then this section generates the glued module freely over the
corresponding patch. -/
private lemma twoOpenModuleSection_unitHom_epi (i : TwoPatch.{u})
    (hi : twoOpenValues O U V x y i = 1) :
    Epi (((twoOpenModuleGlueSheaf O U V a hcomm).unitHomEquiv.symm
      (twoOpenModuleSection O U V a hcomm h)).over (twoOpenCover U V i)) := by
  let s := twoOpenModuleSection O U V a hcomm h
  let e := twoOpenModuleOverIso O U V a hcomm i
  let f := ((twoOpenModuleGlueSheaf O U V a hcomm).unitHomEquiv.symm s).over (twoOpenCover U V i)
  have hf : f ≫ e.hom = 𝟙 (SheafOfModules.unit (O.over (twoOpenCover U V i))) := by
    apply SheafOfModules.hom_ext
    ext W : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    change (O.obj.obj (op W.unop.left) : Type u) at r
    change twoOpenModuleSectionsLinearEquiv O U V a hcomm i W.unop.hom.le
        (r • s.eval (op W.unop.left)) = r
    have he := twoOpenModuleSectionsLinearEquiv_section O U V a hcomm h i W.unop.hom.le
    rw [hi, map_one] at he
    rw [map_smul]
    exact (congrArg (r * ·) he).trans (mul_one r)
  have : IsIso (f ≫ e.hom) := hf ▸ CategoryTheory.IsIso.id _
  have : IsIso f := IsIso.of_isIso_comp_right f e.hom
  exact IsIso.epi_of_iso f

/-! ### Generating sections on a cover -/

/-- Morphisms of sheaves of modules that agree on each member of a cover are equal. -/
private lemma hom_ext_of_over_eq {X : Scheme.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {M N : SheafOfModules.{u} O} {ι : Type u} (W : ι → X.Opens)
    (hW : (Opens.grothendieckTopology X).CoversTop W)
    (f g : SheafOfModules.Hom M N) (h : ∀ i, f.over (W i) = g.over (W i)) : f = g := by
  apply (SheafOfModules.forget O ⋙ PresheafOfModules.toPresheaf O.obj).map_injective
  apply NatTrans.ext
  funext Z
  apply N.isSheaf.hom_ext (hW.cover Z.unop)
  rintro ⟨T, b, ⟨i, ⟨c⟩⟩⟩
  let F := (PresheafOfModules.toPresheaf O.obj).map f.val
  let G := (PresheafOfModules.toPresheaf O.obj).map g.val
  have hh : F.app (op T) = G.app (op T) := by
    have he := congrArg (fun q ↦
      ((PresheafOfModules.toPresheaf (O.over (W i)).obj).map q.val).app
        (op (Over.mk c))) (h i)
    exact he
  change F.app Z ≫ N.val.presheaf.map b.op = G.app Z ≫ N.val.presheaf.map b.op
  exact (F.naturality b.op).symm.trans
    ((congrArg (fun k ↦ M.val.presheaf.map b.op ≫ k) hh).trans (G.naturality b.op))

/-- A morphism of sheaves of modules that is an epimorphism on each member of a cover is an
epimorphism. -/
private lemma epi_of_epi_over {X : Scheme.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {M N : SheafOfModules.{u} O} {ι : Type u} (W : ι → X.Opens)
    (hW : (Opens.grothendieckTopology X).CoversTop W)
    (f : M ⟶ N) (hf : ∀ i, Epi (f.over (W i))) : Epi f := by
  constructor
  intro P g k h
  apply hom_ext_of_over_eq O W hW
  intro i
  let := hf i
  exact (cancel_epi (f.over (W i))).mp (congrArg (fun q ↦ q.over (W i)) h)

/-- Global sections `s i` such that `s i` generates `M` on the member `W i` of a cover generate
`M`. -/
private lemma nonempty_generatingSections_of_unitHom_epi_over {X : Scheme.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (M : SheafOfModules.{u} O) {ι : Type u} (W : ι → X.Opens)
    (hW : (Opens.grothendieckTopology X).CoversTop W) (s : ι → M.sections)
    (hs : ∀ i, Epi ((M.unitHomEquiv.symm (s i)).over (W i))) :
    Nonempty M.GeneratingSections := by
  let p := M.freeHomEquiv.symm s
  have hp : Epi p := by
    apply epi_of_epi_over O W hW
    intro i
    have hi : SheafOfModules.ιFree i ≫ p = M.unitHomEquiv.symm (s i) := by
      rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
      exact congrArg M.unitHomEquiv.symm (congrFun (M.freeHomEquiv.apply_symm_apply s) i)
    have hcomp : (SheafOfModules.ιFree i).over (W i) ≫ p.over (W i) =
        (M.unitHomEquiv.symm (s i)).over (W i) := by
      change (SheafOfModules.overFunctor O (W i)).map (SheafOfModules.ιFree i) ≫
          (SheafOfModules.overFunctor O (W i)).map p = _
      rw [← Functor.map_comp, hi]
    have : Epi ((SheafOfModules.ιFree i).over (W i) ≫ p.over (W i)) := by
      rw [hcomp]
      exact hs i
    exact epi_of_epi (SheafOfModules.ιFree i |>.over (W i)) (p.over (W i))
  exact ⟨⟨ι, s, hp⟩⟩

/-! ### The nonvanishing locus -/

variable {U V} in
/-- The open subsets `U` and `V` with `U ⊔ V = ⊤` cover `X`. -/
private lemma twoOpenCover_coversTop (hcover : U ⊔ V = ⊤) :
    (Opens.grothendieckTopology X).CoversTop (twoOpenCover U V) :=
  (Opens.coversTop_iff _ (twoOpenCover U V)).mpr (top_le_iff.mp (hcover ▸
    sup_le (le_iSup (twoOpenCover U V) TwoPatch.first)
      (le_iSup (twoOpenCover U V) TwoPatch.second)))

/-- The multiplication of the sections of the structure sheaf is commutative. -/
private lemma ringCatSheaf_mul_comm (X : Scheme.{u}) (W : X.Opens)
    (r s : X.ringCatSheaf.obj.obj (op W)) : r * s = s * r :=
  mul_comm (G := Γ(X, W)) r s

/-- The trivialization over a patch of the module glued from two copies of the structure sheaf. -/
private noncomputable def twoOpenModuleTrivialization (a : Γ(X, U ⊓ V)ˣ) (i : TwoPatch) :
    DCAG.SheafDescent.Trivialization X.toRingedSpace.presheaf
      (twoOpenModuleGlueSheaf X.ringCatSheaf U V a (ringCatSheaf_mul_comm X)).val
      (twoOpenCover U V i) where
  θ _ h := twoOpenModuleSectionsLinearEquiv X.ringCatSheaf U V a (ringCatSheaf_mul_comm X) i h.le
  θ_naturality h h' m :=
    (twoOpenAddGlueData X.ringCatSheaf U V a).toGlueData.sectionsEquiv_map i h.le h'.le m

/-- On a patch, the section `(x, y)` vanishes at the points where the germ of `x` or `y` is not a
unit. -/
private lemma twoOpenModuleSection_mem_nonvanishingLocus_iff
    (a : (X.ringCatSheaf.obj.obj (op (U ⊓ V)) : Type u)ˣ)
    {f : X.ringCatSheaf.obj.obj (op U)} {g : X.ringCatSheaf.obj.obj (op V)}
    (h : twoOpenRestriction X.ringCatSheaf inf_le_left f =
      (a : X.ringCatSheaf.obj.obj (op (U ⊓ V))) * twoOpenRestriction X.ringCatSheaf inf_le_right g)
    (i : TwoPatch.{u}) {x : X} (hx : x ∈ twoOpenCover U V i) :
    x ∈ DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace)
        (twoOpenModuleGlueSheaf X.ringCatSheaf U V a (ringCatSheaf_mul_comm X))
        (twoOpenModuleSection X.ringCatSheaf U V a (ringCatSheaf_mul_comm X) h) ↔
      IsUnit (X.presheaf.germ (twoOpenCover U V i) x hx
        (twoOpenValues X.ringCatSheaf U V f g i)) := by
  have hs := (twoOpenModuleSectionsLinearEquiv_section X.ringCatSheaf U V a
    (ringCatSheaf_mul_comm X) h i le_rfl).trans (twoOpenRestriction_refl _ _)
  rw [← hs]
  exact DCAG.NonvanishingTrivialize.mem_nonvanishingLocus_iff_isUnit
    (twoOpenModuleTrivialization U V a i) _ hx

variable {U V} in
/-- Let `X = U ∪ V`, and let `f ∈ Γ(X, U)` and `g ∈ Γ(X, V)` be inverse to one another on `U ⊓ V`.
If the germ of `g` at each point outside `U` lies in the maximal ideal, then `U` is the nonvanishing
open of a global section of a globally generated invertible module. -/
lemma exists_isInvertible_of_inverse_sections
    (hcover : U ⊔ V = ⊤) (f : Γ(X, U)) (g : Γ(X, V))
    (hfg : X.presheaf.map (homOfLE inf_le_left).op f *
      X.presheaf.map (homOfLE inf_le_right).op g = 1)
    (hg : ∀ (x : X) (hx : x ∈ V), x ∉ U →
      X.presheaf.germ V x hx g ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (L : X.Modules)
      (hL : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L)
      (s : L.sections),
      Nonempty L.GeneratingSections ∧
        U = (letI := hL
             DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) L s) := by
  let a : Γ(X, U ⊓ V)ˣ := ⟨X.presheaf.map (homOfLE inf_le_left).op f,
    X.presheaf.map (homOfLE inf_le_right).op g, hfg, (mul_comm _ _).trans hfg⟩
  let b : (X.ringCatSheaf.obj.obj (op (U ⊓ V)) : Type u)ˣ := a
  have h₁ : twoOpenRestriction X.ringCatSheaf inf_le_left (1 : X.ringCatSheaf.obj.obj (op U)) =
      (b : X.ringCatSheaf.obj.obj (op (U ⊓ V))) *
        twoOpenRestriction X.ringCatSheaf inf_le_right g :=
    (map_one _).trans hfg.symm
  have h₂ : twoOpenRestriction X.ringCatSheaf inf_le_left f =
      (b : X.ringCatSheaf.obj.obj (op (U ⊓ V))) *
        twoOpenRestriction X.ringCatSheaf inf_le_right (1 : X.ringCatSheaf.obj.obj (op V)) :=
    (show _ = (b : X.ringCatSheaf.obj.obj (op (U ⊓ V))) from rfl).trans (by rw [map_one, mul_one])
  let M := twoOpenModuleGlueSheaf X.ringCatSheaf U V b (ringCatSheaf_mul_comm X)
  let s : TwoPatch.{u} → M.sections
    | .first => twoOpenModuleSection X.ringCatSheaf U V b (ringCatSheaf_mul_comm X) h₁
    | .second => twoOpenModuleSection X.ringCatSheaf U V b (ringCatSheaf_mul_comm X) h₂
  refine ⟨M, DCAG.SheafOfModules.isInvertible_of_coversTop_iso_unit _ _ M
    (twoOpenCover_coversTop hcover)
    (twoOpenModuleOverIso X.ringCatSheaf U V b (ringCatSheaf_mul_comm X)), s .first,
    nonempty_generatingSections_of_unitHom_epi_over _ M (twoOpenCover U V)
      (twoOpenCover_coversTop hcover) s ?_, Opens.ext (Set.ext fun x ↦ ?_)⟩
  · rintro (_ | _)
    · exact twoOpenModuleSection_unitHom_epi _ U V b (ringCatSheaf_mul_comm X) h₁ .first rfl
    · exact twoOpenModuleSection_unitHom_epi _ U V b (ringCatSheaf_mul_comm X) h₂ .second rfl
  · by_cases hx : x ∈ U
    · exact iff_of_true hx ((twoOpenModuleSection_mem_nonvanishingLocus_iff U V b h₁ .first hx).mpr
        (isUnit_one.map (X.presheaf.germ U x hx).hom))
    · have hxV : x ∈ V := (show x ∈ U ⊔ V from hcover ▸ Opens.mem_top x).resolve_left hx
      exact iff_of_false hx fun hs ↦ (IsLocalRing.mem_maximalIdeal _).mp (hg x hxV hx)
        ((twoOpenModuleSection_mem_nonvanishingLocus_iff U V b h₁ .second hxV).mp hs)

end AlgebraicGeometry.NoetherianDimensionOne

end
