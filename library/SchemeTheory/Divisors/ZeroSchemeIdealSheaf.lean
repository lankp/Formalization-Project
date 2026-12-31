/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.ZeroSchemeRegular

/-!
# The dual of an invertible sheaf is the ideal sheaf of the zero scheme of a regular section

Let `X` be a scheme, `L` an invertible `𝒪_X`-module and `s ∈ Γ(X, L)` a global section with zero
scheme `E = Z(s)` ([Stacks, Tag 02OQ]). Evaluation at `s` is a morphism `L^∨ ⟶ 𝒪_X`, which maps onto
the ideal sheaf `ℐ_E`. If `s` is regular, it is an isomorphism `L^∨ ≅ ℐ_E`, and its dual is an
isomorphism `L ≅ 𝒪_X(E)` that sends `s` to the canonical section `1_E`.

## Main definitions

* `AlgebraicGeometry.dualEvalLinearMap`: a section of the dual `L^∨` over an open, as a linear
  functional on the sections of `L` there
* `AlgebraicGeometry.dualEvalHom`: evaluation at a global section `s` of `L`, as a morphism `σ : L^∨
  ⟶ 𝒪_X` of `𝒪_X`-modules: over an open `U` it sends a functional `t` on `L|_U` to its value at
  `s|_U`
* `AlgebraicGeometry.zeroSchemeIdealHom`: the morphism `L^∨ ⟶ ℐ_{Z(s)}` induced by evaluation at `s`

## Main results

* `AlgebraicGeometry.isIso_zeroSchemeIdealModuleHom`: evaluation at a nonzerodivisor section `s` of
  an invertible module `L` is an isomorphism `L^∨ ≅ ℐ_{Z(s)}`
* `AlgebraicGeometry.isIso_toDoubleDual_of_isInvertible`: an invertible module is reflexive: the
  canonical map `L ⟶ L^∨∨` is an isomorphism
* `AlgebraicGeometry.invertibleSheafIsoZeroScheme`: the isomorphism `L ≅ 𝒪_X(Z(s))` for an
  invertible module `L` and a nonzerodivisor global section `s`
* `AlgebraicGeometry.invertibleSheafIsoZeroScheme_section`: under
  `AlgebraicGeometry.invertibleSheafIsoZeroScheme` the section `s` becomes the canonical section
  `1_{Z(s)}`
* `AlgebraicGeometry.invertibleSheafIsoZeroSchemeOfIsRegularSection`: the isomorphism `M ≅
  𝒪_X(Z(t))` for an invertible module `M` and a regular global section `t`
* `AlgebraicGeometry.invertibleSheafIsoZeroSchemeOfIsRegularSection_section`: the isomorphism `M ≅
  𝒪_X(Z(t))` carries the regular section `t` to the canonical section of `𝒪_X(Z(t))`
* `AlgebraicGeometry.exists_app_eq_of_locally`: a morphism of sheaves of modules which is injective
  on sections has a section of its target in its image as soon as this holds locally

## References

* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The dual `L^∨` of an `𝒪_X`-module, as a sheaf of modules over the structure sheaf of the
underlying ringed space. -/
abbrev dualModule (L : X.Modules) :
    SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
  dualSheaf L

/-- The ideal sheaf `ℐ_D` of a closed subscheme as an object of `X.Modules`. -/
abbrev idealSheafModule (I : X.IdealSheafData) : X.Modules := DCAG.Divisors.negativeTwist' I

/-! ### Evaluation at a global section -/

/-- A section of the dual `L^∨` over an open, as a linear functional on the sections of `L` there.
-/
def dualEvalLinearMap (L : X.Modules) {U : X.Opens} (t : Γ(dualSheaf L, U)) :
    Γ(L, U) →ₗ[Γ(X, U)] Γ(X, U) where
  toFun x := evalAt L t x
  map_add' x y := evalAt_add_right L t x y
  map_smul' a x := evalAt_smul_right L a t x

/-- Evaluation of a section of the dual at a global section commutes with restriction. -/
theorem evalAt_res_top (L : X.Modules) (s : Γ(L, (⊤ : X.Opens))) {U W : X.Opens} (h : W ≤ U)
    (t : Γ(dualSheaf L, U)) :
    evalAt L ((dualSheaf L).presheaf.map (homOfLE h).op t)
        (L.presheaf.map (homOfLE le_top).op s) =
      X.presheaf.map (homOfLE h).op (evalAt L t (L.presheaf.map (homOfLE le_top).op s)) := by
  have h3 : L.presheaf.map (homOfLE h).op (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) =
      L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s := by
    rw [← L.presheaf.map_comp_apply]
    congr 1
  rw [← h3]
  exact evalAt_map L h t _

/-- Evaluation at a global section `s` of `L`, as a morphism `σ : L^∨ ⟶ 𝒪_X` of `𝒪_X`-modules: over
an open `U` it sends a functional `t` on `L|_U` to its value at `s|_U`. -/
def dualEvalHom (L : X.Modules) (s : Γ(L, (⊤ : X.Opens))) :
    dualSheaf L ⟶ (SheafOfModules.unit (structureSheaf X.sheaf) : X.Modules) where
  val :=
    { app := fun U => ModuleCat.homAddEquiv.symm
        { toFun := fun t => evalAt L (V := U.unop) t (L.presheaf.map (homOfLE le_top).op s)
          map_add' := fun t t' => evalAt_add L t t' _
          map_smul' := fun a t => evalAt_smul L a t _ }
      naturality := fun {U V} i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        have hle : V.unop ≤ U.unop := leOfHom i.unop
        have hi : i = (homOfLE hle).op := Subsingleton.elim _ _
        subst hi
        have h3 : L.presheaf.map (homOfLE hle).op (L.presheaf.map (homOfLE le_top).op s) =
            L.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op s := by
          rw [← L.presheaf.map_comp_apply]
          congr 1
        change evalAt L (V := V.unop) ((dualSheaf L).presheaf.map (homOfLE hle).op t)
            (L.presheaf.map (homOfLE le_top).op s) = _
        rw [← h3]
        exact evalAt_map L hle t _ }

/-! ### Gluing preimages under an injective morphism -/

/-- Restricting a local preimage: if `m` over `W` has image the restriction of `n`, then the
restriction of `m` to a smaller open has image the restriction of `n` there. -/
private theorem app_resLE_of_app_eq {T : TopCat.{u}} {O : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
    {M N : PresheafOfModules.{u} O} (φ : M ⟶ N) {V W : Opens T} (hWV : W ≤ V)
    {n : N.obj (op V)} {m : M.obj (op W)} (hm : φ.app (op W) m = N.resLE hWV n)
    {Z : Opens T} (hZ : Z ≤ W) :
    φ.app (op Z) (M.resLE hZ m) = N.resLE (hZ.trans hWV) n := by
  rw [PresheafOfModules.app_resLE φ hZ m, hm, PresheafOfModules.resLE_resLE]

/-- A morphism of sheaves of modules which is injective on sections has a section of its target in
its image as soon as this holds locally. -/
theorem exists_app_eq_of_locally {T : TopCat.{u}} {O : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
    {M N : PresheafOfModules.{u} O}
    (hM : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (T : Type u)) M.presheaf)
    (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (T : Type u)) N.presheaf)
    (φ : M ⟶ N) (hinj : ∀ V : Opens T, Function.Injective fun m => φ.app (op V) m)
    {V : Opens T} (n : N.obj (op V))
    (hloc : ∀ y ∈ V, ∃ (W : Opens T) (hWV : W ≤ V), y ∈ W ∧
      ∃ m : M.obj (op W), φ.app (op W) m = N.resLE hWV n) :
    ∃ m : M.obj (op V), φ.app (op V) m = n := by
  classical
  choose W hWV hyW m hm using hloc
  set K : Type u := {y : T // y ∈ V} with hK
  set W' : K → Opens T := fun k => W k.1 k.2 with hW'
  have hW'V : ∀ k, W' k ≤ V := fun k => hWV k.1 k.2
  have hcov : V ≤ ⨆ k, W' k := fun y hy =>
    TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyW y hy⟩
  have hcompat : ∀ k l : K, M.resLE (inf_le_left : W' k ⊓ W' l ≤ W' k) (m k.1 k.2) =
      M.resLE (inf_le_right : W' k ⊓ W' l ≤ W' l) (m l.1 l.2) :=
    fun k l => hinj (W' k ⊓ W' l)
      ((app_resLE_of_app_eq φ (hW'V k) (hm k.1 k.2) inf_le_left).trans
        (app_resLE_of_app_eq φ (hW'V l) (hm l.1 l.2) inf_le_right).symm)
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing_of_isSheafPresheaf hM
    W' hW'V hcov (fun k => m k.1 k.2) hcompat
  refine ⟨t, TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf hN W' hW'V hcov fun k => ?_⟩
  rw [← PresheafOfModules.app_resLE φ (hW'V k) t, ht k, hm k.1 k.2]

/-! ### Rank-one dual bases -/

/-- The basis section of a rank-one dual basis of `L` over `W`. -/
def dualBasisSection (L : X.Modules) {W : X.Opens}
    (b : DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property
      L W) : Γ(L, W) := b.e

/-- The dual coordinate of a rank-one dual basis of `L` over `W`. -/
def dualBasisCoord (L : X.Modules) {W : X.Opens}
    (b : DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property
      L W) : Γ(dualSheaf L, W) := b.lam

/-- Evaluation at a fixed section is injective on functionals once it has trivial kernel. -/
private theorem injective_evalAt_of_eq_zero (L : X.Modules) {U : X.Opens} (g : Γ(L, U))
    (h : ∀ t : Γ(dualSheaf L, U), evalAt L t g = 0 → t = 0) :
    Function.Injective fun t : Γ(dualSheaf L, U) => evalAt L t g :=
  (injective_iff_map_eq_zero
    (AddMonoidHom.mk' (fun t : Γ(dualSheaf L, U) => evalAt L t g)
      fun a b => evalAt_add L a b g)).2 h

section DualBasis

variable {L : X.Modules} {W : X.Opens}
  (b : DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
    (structureSheafRing X.toRingedSpace).property
    L W)

/-- A section of `L` over `W` is its own coordinate times the basis section. -/
theorem smul_dualBasisSection (g : Γ(L, W)) :
    evalAt L (dualBasisCoord L b) g • dualBasisSection L b = g := b.coord_smul g

/-- The dual coordinate takes the value `1` on the basis section. -/
theorem evalAt_dualBasisSection :
    evalAt L (dualBasisCoord L b) (dualBasisSection L b) = 1 := b.eval_self

/-- A functional on `L|_W` is determined by its value on the basis section: it is the coordinate
times that value. -/
theorem evalAt_eq_mul_evalAt_dualBasisSection (t : Γ(dualSheaf L, W)) (g : Γ(L, W)) :
    evalAt L t g = evalAt L (dualBasisCoord L b) g * evalAt L t (dualBasisSection L b) :=
  (congrArg (fun y : Γ(L, W) => evalAt L t y) (smul_dualBasisSection b g)).symm.trans
    ((evalAt_smul_right L _ t _).trans (smul_eq_mul _ _))

/-- A section of `L` over `W` whose coordinate vanishes is zero. -/
theorem eq_zero_of_evalAt_dualBasisOne_eq_zero (g : Γ(L, W))
    (h : evalAt L (dualBasisCoord L b) g = 0) : g = 0 := by
  rw [← smul_dualBasisSection b g, h, zero_smul]

/-- The coordinate map of a rank-one dual basis is injective on sections over `W`. -/
theorem injective_evalAt_dualBasisOne :
    Function.Injective (fun g : Γ(L, W) => evalAt L (dualBasisCoord L b) g) := by
  exact (injective_iff_map_eq_zero (dualEvalLinearMap L (dualBasisCoord L b))).2
    (eq_zero_of_evalAt_dualBasisOne_eq_zero b)

/-- The coordinate map of a rank-one dual basis hits every section of the structure sheaf. -/
theorem evalAt_smul_dualBasisSection (r : Γ(X, W)) :
    evalAt L (dualBasisCoord L b) (r • dualBasisSection L b) = r :=
  (evalAt_smul_right L r (dualBasisCoord L b) (dualBasisSection L b)).trans
    (by rw [evalAt_dualBasisSection, smul_eq_mul, mul_one])

/-- The coordinate of a rank-one dual basis of `L` over `W`, as a linear equivalence `Γ(L, W) ≃ₗ
Γ(X, W)`. -/
def dualBasisOneCoordEquiv : Γ(L, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  LinearEquiv.ofBijective (dualEvalLinearMap L (dualBasisCoord L b))
    ⟨injective_evalAt_dualBasisOne b,
      fun r => ⟨r • dualBasisSection L b, evalAt_smul_dualBasisSection b r⟩⟩

/-- The coordinate of a rank-one dual basis is injective as a functional on the dual: a
section of `L^∨` over `W` killing the basis section is zero. -/
theorem injective_evalAt_dualBasisSection :
    Function.Injective fun t : Γ(dualSheaf L, W) => evalAt L t (dualBasisSection L b) := by
  exact injective_evalAt_of_eq_zero L _ fun t => b.eq_zero_of_eval_e t

/-- Given a rank-one dual basis of `L` over `W`, a section of `L^∨` over `W` is its value on the
basis section times the dual coordinate. -/
theorem smul_dualBasisCoord (t : Γ(dualSheaf L, W)) :
    evalAt L t (dualBasisSection L b) • dualBasisCoord L b = t := by
  refine injective_evalAt_dualBasisSection b ?_
  change evalAt L (evalAt L t (dualBasisSection L b) • dualBasisCoord L b)
      (dualBasisSection L b) = evalAt L t (dualBasisSection L b)
  rw [evalAt_smul, evalAt_dualBasisSection, smul_eq_mul, mul_one]

end DualBasis

/-- An invertible module has a rank-one dual basis on a neighbourhood of every point. -/
theorem exists_dualBasisOne_of_isInvertible (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ Nonempty (DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property
      L V) := by
  have hL : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property
      L := ‹_›
  obtain ⟨V, hxV, a, ha⟩ :=
    DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible (X := X.toRingedSpace) L x
  exact ⟨V, hxV, ⟨DCAG.SheafOfModules.DualBasisOne.ofTrivialization
    (DCAG.SheafOfModules.isoUnitOver L V a ha)⟩⟩

/-- Every point of an open has a neighbourhood inside it which is affine and over which `L` has a
rank-one dual basis. -/
theorem exists_affineOpen_dualBasisOne_of_isInvertible (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {U : X.Opens} (x : X)
    (hxU : x ∈ U) :
    ∃ (V : X.affineOpens) (_ : x ∈ (V : X.Opens)) (_ : (V : X.Opens) ≤ U),
      Nonempty (DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
        (structureSheafRing X.toRingedSpace).property
        L (V : X.Opens)) := by
  obtain ⟨V₀, hxV₀, ⟨b₀⟩⟩ := exists_dualBasisOne_of_isInvertible L x
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U ⊓ V₀ from ⟨hxU, hxV₀⟩)
      (U ⊓ V₀).isOpen
  exact ⟨⟨V, hV⟩, hxV, fun y hy => (hVle hy).1,
    ⟨b₀.restrict (homOfLE fun y hy => (hVle hy).2)⟩⟩

/-! ### Reflexivity of an invertible module -/

/-- The isomorphism of duals induced by an isomorphism of `𝒪_X`-modules. -/
def dualMapIso {F G : X.Modules} (e : F ≅ G) : dualSheaf G ≅ dualSheaf F where
  hom := dualMap e.hom
  inv := dualMap e.inv
  hom_inv_id := by rw [← dualMap_comp, e.inv_hom_id, dualMap_id]
  inv_hom_id := by rw [← dualMap_comp, e.hom_inv_id, dualMap_id]

section DoubleDual

variable (L : X.Modules)

section Trivialized

variable {V : X.Opens}
  (b : DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
    (structureSheafRing X.toRingedSpace).property
    L V)

/-- The value of the image under the canonical map to the double dual of a multiple of the basis
section of a rank-one dual basis. -/
theorem toDoubleDual_pairing_smul (c : Γ(X, V)) (W : Over V) (lam : Γ(dualSheaf L, W.left)) :
    dualPairing (dualSheaf L)
        (Scheme.Modules.Hom.app (toDoubleDual L) V (c • dualBasisSection L b)) W lam =
      X.presheaf.map (homOfLE (leOfHom W.hom)).op c *
        evalAt L lam (dualBasisSection L (b.restrict (homOfLE (leOfHom W.hom)))) := by
  rw [toDoubleDual_dualPairing, presheaf_map_hom_eq L _ W, Scheme.Modules.map_smul]
  exact (evalAt_smul_right L _ lam _).trans (smul_eq_mul _ _)

/-- A functional on `L^∨|_V` is determined by its value on the dual coordinate of a rank-one dual
basis: `L^∨|_V` is free of rank one on that coordinate. -/
theorem dualPairing_eq_mul_evalAt (μ : Γ(dualSheaf (dualSheaf L), V)) (W : Over V)
    (lam : Γ(dualSheaf L, W.left)) :
    dualPairing (dualSheaf L) μ W lam =
      evalAt L lam (dualBasisSection L (b.restrict (homOfLE (leOfHom W.hom)))) *
        X.presheaf.map (homOfLE (leOfHom W.hom)).op
          (evalAt (dualSheaf L) μ (dualBasisCoord L b)) := by
  refine (dualPairing_terminal (dualSheaf L) μ W lam).symm.trans ?_
  conv_lhs => rw [← smul_dualBasisCoord (b.restrict (homOfLE (leOfHom W.hom))) lam]
  refine (evalAt_smul_right (dualSheaf L) _ _ _).trans ?_
  rw [smul_eq_mul]
  exact congrArg
    (fun z => evalAt L lam (dualBasisSection L (b.restrict (homOfLE (leOfHom W.hom)))) * z)
    (evalAt_map (dualSheaf L) (leOfHom W.hom) μ (dualBasisCoord L b))

/-- Over an open carrying a rank-one dual basis, the canonical map to the double dual is surjective
on sections: the functional `μ` is the image of its value on the dual coordinate times the basis
section. -/
theorem toDoubleDual_app_smul_dualBasisSection (μ : Γ(dualSheaf (dualSheaf L), V)) :
    Scheme.Modules.Hom.app (toDoubleDual L) V
      (evalAt (dualSheaf L) μ (dualBasisCoord L b) • dualBasisSection L b) = μ := by
  refine dualPairing_ext (F := dualSheaf L) fun W lam => ?_
  rw [toDoubleDual_pairing_smul, dualPairing_eq_mul_evalAt L b μ W lam, mul_comm]

end Trivialized

variable [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- A section of an invertible module killed by the canonical map to the double dual is zero:
over a trivializing open its coordinate in a rank-one dual basis is one of the values that are
killed. -/
theorem eq_zero_of_toDoubleDual_eq_zero {U : X.Opens} (x : Γ(L, U))
    (h : Scheme.Modules.Hom.app (toDoubleDual L) U x = 0) : x = 0 := by
  refine DCAG.SheafOfModules.eq_zero_of_locally_zero' L x fun y hy => ?_
  obtain ⟨V, hyV, hVU, ⟨b⟩⟩ := exists_affineOpen_dualBasisOne_of_isInvertible L y hy
  refine ⟨(V : X.Opens), homOfLE hVU, hyV, ?_⟩
  have hval : evalAt L (dualBasisCoord L b) (L.presheaf.map (homOfLE hVU).op x) = 0 :=
    congrArg (fun t : Γ(dualSheaf (dualSheaf L), U) =>
      dualPairing (dualSheaf L) t (Over.mk (homOfLE hVU)) (dualBasisCoord L b)) h
  exact eq_zero_of_evalAt_dualBasisOne_eq_zero b _ hval

/-- The canonical map of an invertible module to its double dual is injective on sections over
every open. -/
theorem injective_toDoubleDual_app (U : X.Opens) :
    Function.Injective fun x : Γ(L, U) => Scheme.Modules.Hom.app (toDoubleDual L) U x := by
  exact (injective_iff_map_eq_zero (Scheme.Modules.Hom.app (toDoubleDual L) U).hom).2
    (eq_zero_of_toDoubleDual_eq_zero L)

/-- An invertible module is reflexive: the canonical map `L ⟶ L^∨∨` is an isomorphism. -/
@[ega "IV 18.5.1" "special case"]
theorem isIso_toDoubleDual_of_isInvertible : IsIso (toDoubleDual L) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U => ?_
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨injective_toDoubleDual_app L U, fun μ => ?_⟩
  refine exists_app_eq_of_locally L.isSheaf (dualSheaf (dualSheaf L)).isSheaf
    (toDoubleDual L).val (fun V => injective_toDoubleDual_app L V) μ fun y hy => ?_
  obtain ⟨V, hyV, hVU, ⟨b⟩⟩ := exists_affineOpen_dualBasisOne_of_isInvertible L y hy
  exact ⟨(V : X.Opens), hVU, hyV, _, toDoubleDual_app_smul_dualBasisSection L b _⟩

end DoubleDual

/-! ### The factorization through the ideal sheaf of the zero scheme -/

section ZeroScheme

variable (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  (s : Γ(L, (⊤ : X.Opens)))

/-- The value at `s` of a section of `L^∨` over an affine open lies in the ideal of the zero scheme
of `s`. -/
theorem evalAt_mem_zeroScheme_ideal (V : X.affineOpens)
    (t : Γ(dualSheaf L, (V : X.Opens))) :
    evalAt L t (L.presheaf.map (homOfLE le_top).op s) ∈ (zeroScheme X L s).ideal V := by
  rw [zeroScheme_ideal X L s V]
  exact Ideal.subset_span ⟨dualEvalLinearMap L t, rfl⟩

/-- Evaluation at `s`, as a morphism of sheaves of modules over the structure sheaf of the
underlying ringed space. -/
abbrev dualEvalShHom :
    dualModule L ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace) :=
  dualEvalHom L s

/-- The value at `s` of a section of `L^∨` over an open is a section of the ideal sheaf of the zero
scheme of `s`. -/
theorem exists_idealSheafSection_evalAt (U : X.Opens) (t : Γ(dualSheaf L, U)) :
    ∃ y, DCAG.Divisors.idealSheafSection (zeroScheme X L s) y =
      evalAt L t (L.presheaf.map (homOfLE le_top).op s) := by
  refine exists_app_eq_of_locally
    (DCAG.Divisors.idealSheafOfModules (zeroScheme X L s)).isSheaf
    (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).isSheaf
    (kernel.ι (DCAG.Divisors.subschemeStructureHom (zeroScheme X L s))).val
    (fun V => DCAG.Divisors.idealSheafSection_injective _) _ fun y hy => ?_
  obtain ⟨-, ⟨W, hW, rfl⟩, hyW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hy U.isOpen
  refine ⟨W, hWU, hyW, ?_⟩
  obtain ⟨z, hz⟩ := (DCAG.Divisors.mem_ideal_iff_exists_idealSheafSection _ ⟨W, hW⟩ _).1
    (evalAt_mem_zeroScheme_ideal L s ⟨W, hW⟩ ((dualSheaf L).presheaf.map (homOfLE hWU).op t))
  exact ⟨z, hz.trans (evalAt_res_top L s hWU t)⟩

/-- The composite of evaluation at `s` with `𝒪_X ⟶ i_* 𝒪_{Z(s)}` is zero. -/
theorem dualEvalHom_comp_subschemeStructureHom :
    dualEvalShHom L s ≫ DCAG.Divisors.subschemeStructureHom (zeroScheme X L s) = 0 := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun t => ?_))
  change (DCAG.Divisors.subschemeStructureHom (zeroScheme X L s)).val.app U
      (Scheme.Modules.Hom.app (dualEvalHom L s) U.unop t) = 0
  obtain ⟨y, hy⟩ := exists_idealSheafSection_evalAt L s U.unop t
  exact (congrArg (fun r : Γ(X, U.unop) =>
      (DCAG.Divisors.subschemeStructureHom (zeroScheme X L s)).val.app U r) hy).symm.trans
    (DCAG.Divisors.subschemeι_app_idealSheafSection _ y)

/-- The morphism `L^∨ ⟶ ℐ_{Z(s)}` induced by evaluation at `s`. -/
def zeroSchemeIdealHom :
    dualModule L ⟶ DCAG.Divisors.idealSheafOfModules (zeroScheme X L s) :=
  kernel.lift (DCAG.Divisors.subschemeStructureHom (zeroScheme X L s)) (dualEvalShHom L s)
    (dualEvalHom_comp_subschemeStructureHom L s)

/-- The factorization composed with the inclusion of the ideal sheaf is evaluation at `s`: on
sections over an open, the section of the ideal sheaf it produces is the value of `σ`. -/
theorem idealSheafSection_zeroSchemeIdealHom (U : X.Opens) (t : Γ(dualSheaf L, U)) :
    DCAG.Divisors.idealSheafSection (zeroScheme X L s)
        ((zeroSchemeIdealHom L s).val.app (op U) t) =
      evalAt L t (L.presheaf.map (homOfLE le_top).op s) :=
  congrArg (fun φ : dualModule L ⟶ _ => φ.val.app (op U) t)
    (kernel.lift_ι (DCAG.Divisors.subschemeStructureHom (zeroScheme X L s)) (dualEvalShHom L s)
      (dualEvalHom_comp_subschemeStructureHom L s))

/-! ### The identification of the dual with the ideal sheaf -/

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- Multiplication by a nonzerodivisor global section is injective on the sections over every open.
-/
theorem injective_smul_res_of_isRegularSection (sec : L.sections)
    (hsec : IsRegularSection X.sheaf.obj X.ringCatSheaf.property sec) (U : X.Opens) :
    Function.Injective fun r : Γ(X, U) =>
      r • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sec.eval (op ⊤)) := by
  intro r r' h
  refine Scheme.Modules.injective_unitHomEquiv_symm_app_of_isRegularSection L sec hsec U ?_
  rw [Scheme.Modules.unitHomEquiv_symm_app_apply L sec U r,
    Scheme.Modules.unitHomEquiv_symm_app_apply L sec U r']
  exact h

variable (hreg : ∀ U : X.Opens, Function.Injective fun r : Γ(X, U) =>
  r • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
include hreg in
/-- The coordinate of a nonzerodivisor section in a rank-one dual basis is a nonzerodivisor. -/
theorem isRegular_evalAt_dualBasisOne {W : X.Opens}
    (b : DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property
      L W) :
    IsRegular (evalAt L (dualBasisCoord L b) (L.presheaf.map (homOfLE le_top).op s)) := by
  refine isLeftRegular_iff_isRegular.mp fun r r' hrr' => ?_
  refine hreg W (injective_evalAt_dualBasisOne b ?_)
  change evalAt L (dualBasisCoord L b)
      (r • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s) =
    evalAt L (dualBasisCoord L b) (r' • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s)
  rw [evalAt_smul_right, evalAt_smul_right, smul_eq_mul, smul_eq_mul, mul_comm r, mul_comm r']
  exact hrr'

include hreg in
/-- A section of `L^∨` whose value at a nonzerodivisor section is zero is zero. -/
theorem eq_zero_of_evalAt_eq_zero {U : X.Opens} (t : Γ(dualSheaf L, U))
    (ht : evalAt L t (L.presheaf.map (homOfLE le_top).op s) = 0) : t = 0 := by
  refine DCAG.SheafOfModules.eq_zero_of_locally_zero' (dualModule L) t fun y hy => ?_
  obtain ⟨V, hyV, hVU, ⟨b⟩⟩ := exists_affineOpen_dualBasisOne_of_isInvertible L y hy
  refine ⟨(V : X.Opens), homOfLE hVU, hyV, ?_⟩
  have hres : evalAt L ((dualSheaf L).presheaf.map (homOfLE hVU).op t)
      (L.presheaf.map (homOfLE le_top).op s) = 0 := by
    rw [evalAt_res_top L s hVU t, ht, map_zero]
  have hmul := evalAt_eq_mul_evalAt_dualBasisSection b
    ((dualSheaf L).presheaf.map (homOfLE hVU).op t) (L.presheaf.map (homOfLE le_top).op s)
  exact b.eq_zero_of_eval_e _
    ((isRegular_evalAt_dualBasisOne L s hreg b).left
      ((hmul.symm.trans hres).trans (mul_zero _).symm))

include hreg in
/-- Evaluation at a nonzerodivisor section is injective on the sections of the dual over every
open. -/
theorem injective_evalAt_of_isRegular (U : X.Opens) :
    Function.Injective fun t : Γ(dualSheaf L, U) =>
      evalAt L t (L.presheaf.map (homOfLE le_top).op s) := by
  exact injective_evalAt_of_eq_zero L _ fun t => eq_zero_of_evalAt_eq_zero L s hreg t

include hreg in
/-- The factorization through the ideal sheaf is injective on sections over every open: the
inclusion of the ideal sheaf is injective and the composite is evaluation at `s`. -/
theorem injective_zeroSchemeIdealHom_app (U : X.Opens) :
    Function.Injective fun t : Γ(dualSheaf L, U) =>
      (zeroSchemeIdealHom L s).val.app (op U) t := by
  intro t t' h
  refine injective_evalAt_of_isRegular L s hreg U ?_
  refine (idealSheafSection_zeroSchemeIdealHom L s U t).symm.trans ?_
  refine Eq.trans (congrArg (DCAG.Divisors.idealSheafSection (zeroScheme X L s)) h) ?_
  exact idealSheafSection_zeroSchemeIdealHom L s U t'

/-- On an affine open carrying a rank-one dual basis of `L`, the defining ideal of `Z(s)` is
generated by the coordinate of `s`. -/
theorem zeroScheme_ideal_eq_span_evalAt (V : X.affineOpens)
    (b : DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property
      L (V : X.Opens)) :
    (zeroScheme X L s).ideal V =
      Ideal.span ({evalAt L (dualBasisCoord L b) (L.presheaf.map (homOfLE le_top).op s)} :
        Set Γ(X, (V : X.Opens))) :=
  zeroScheme_ideal_of_trivialization X L s V (dualBasisOneCoordEquiv b) _ rfl

include hreg in
/-- The morphism `L^∨ ⟶ ℐ_{Z(s)}` is surjective on sections over every open. -/
theorem surjective_zeroSchemeIdealHom_app (U : X.Opens) :
    Function.Surjective fun t : Γ(dualSheaf L, U) =>
      (zeroSchemeIdealHom L s).val.app (op U) t := by
  intro y
  refine exists_app_eq_of_locally (dualModule L).isSheaf
    (DCAG.Divisors.idealSheafOfModules (zeroScheme X L s)).isSheaf
    (zeroSchemeIdealHom L s).val
    (fun V => injective_zeroSchemeIdealHom_app L s hreg V) y fun z hz => ?_
  obtain ⟨V, hzV, hVU, ⟨b⟩⟩ := exists_affineOpen_dualBasisOne_of_isInvertible L z hz
  obtain ⟨V, hV⟩ := V
  refine ⟨V, hVU, hzV, ?_⟩
  have hmem : DCAG.Divisors.idealSheafSection (zeroScheme X L s)
      ((DCAG.Divisors.idealSheafOfModules (zeroScheme X L s)).val.resLE hVU y) ∈
      (zeroScheme X L s).ideal ⟨V, hV⟩ :=
    (DCAG.Divisors.mem_ideal_iff_exists_idealSheafSection _ ⟨V, hV⟩ _).2 ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1
    ((zeroScheme_ideal_eq_span_evalAt L s ⟨V, hV⟩ b) ▸ hmem)
  refine ⟨d • (dualBasisCoord L b), DCAG.Divisors.idealSheafSection_injective _ ?_⟩
  refine (idealSheafSection_zeroSchemeIdealHom L s V (d • (dualBasisCoord L b))).trans ?_
  rw [hd, evalAt_smul, smul_eq_mul, mul_comm]

/-! ### The invertible sheaf of the zero scheme of a regular section -/

/-- The value of the canonical section `1_D` on a section of the ideal sheaf is that section read as
a section of the structure sheaf ([Stacks, Tag 01WX (2)]). -/
theorem dualPairing_canonicalSection (I : X.IdealSheafData) (W : Over (⊤ : X.Opens))
    (y : Γ(idealSheafModule I, W.left)) :
    dualPairing (idealSheafModule I) ((DCAG.Divisors.canonicalSection' I).val (op ⊤)) W y =
      DCAG.Divisors.idealSheafSection I y := rfl

/-- The morphism `L^∨ ⟶ ℐ_{Z(s)}` induced by evaluation at `s`, in `X.Modules`. -/
def zeroSchemeIdealModuleHom : dualSheaf L ⟶ idealSheafModule (zeroScheme X L s) :=
  zeroSchemeIdealHom L s

/-- The factorization composed with the inclusion of the ideal sheaf is evaluation at `s`. -/
theorem idealSheafSection_zeroSchemeIdealModuleHom (U : X.Opens) (t : Γ(dualSheaf L, U)) :
    DCAG.Divisors.idealSheafSection (zeroScheme X L s)
        (Scheme.Modules.Hom.app (zeroSchemeIdealModuleHom L s) U t) =
      evalAt L t (L.presheaf.map (homOfLE le_top).op s) :=
  idealSheafSection_zeroSchemeIdealHom L s U t

include hreg in
/-- Evaluation at a nonzerodivisor section `s` of an invertible module `L` is an isomorphism `L^∨ ≅
ℐ_{Z(s)}`. -/
theorem isIso_zeroSchemeIdealModuleHom : IsIso (zeroSchemeIdealModuleHom L s) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨injective_zeroSchemeIdealHom_app L s hreg U, surjective_zeroSchemeIdealHom_app L s hreg U⟩

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- The value on a section of `ℐ_D` of the image of `s` under the canonical map to the double
dual, transported along the dual of a morphism `ℐ_D ⟶ L^∨`. -/
theorem dualMap_toDoubleDual_pairing {I : X.IdealSheafData}
    (ι : idealSheafModule I ⟶ dualSheaf L) (W : Over (⊤ : X.Opens))
    (y : Γ(idealSheafModule I, W.left)) :
    dualPairing (idealSheafModule I)
        (Scheme.Modules.Hom.app (toDoubleDual L ≫ dualMap ι) ⊤ s) W y =
      evalAt L (Scheme.Modules.Hom.app ι W.left y)
        (L.presheaf.map (homOfLE le_top).op s) := by
  refine (dualPairing_dualMap ι (Scheme.Modules.Hom.app (toDoubleDual L) ⊤ s) W y).trans ?_
  exact congrArg (fun z : Γ(L, W.left) =>
    evalAt L (Scheme.Modules.Hom.app ι W.left y) z) (presheaf_map_hom_eq L s W)

/-- If `ι : ℐ_{Z(s)} ⟶ L^∨` is a section of the morphism induced by evaluation at `s`, then the
composite `L ⟶ L^∨∨ ⟶ 𝒪_X(Z(s))` carries `s` to the canonical section `1_{Z(s)}`. -/
theorem toDoubleDual_dualMap_eq_canonicalSection
    (ι : idealSheafModule (zeroScheme X L s) ⟶ dualSheaf L)
    (hι : ι ≫ zeroSchemeIdealModuleHom L s = 𝟙 _) :
    Scheme.Modules.Hom.app (toDoubleDual L ≫ dualMap ι) ⊤ s =
      (DCAG.Divisors.canonicalSection' (zeroScheme X L s)).val (op ⊤) := by
  refine dualPairing_ext (F := idealSheafModule (zeroScheme X L s)) fun W y => ?_
  have h := congrArg (fun φ => Scheme.Modules.Hom.app φ W.left y) hι
  have h4 : Scheme.Modules.Hom.app (zeroSchemeIdealModuleHom L s) W.left
      (Scheme.Modules.Hom.app ι W.left y) = y := h
  refine (dualMap_toDoubleDual_pairing L s ι W y).trans ?_
  rw [dualPairing_canonicalSection]
  exact (idealSheafSection_zeroSchemeIdealModuleHom L s W.left
      (Scheme.Modules.Hom.app ι W.left y)).symm.trans
    (congrArg (DCAG.Divisors.idealSheafSection (zeroScheme X L s)) h4)

include hreg in
/-- The isomorphism `L ≅ 𝒪_X(Z(s))` for an invertible module `L` and a nonzerodivisor global section
`s`. -/
def invertibleSheafIsoZeroScheme : L ≅ DCAG.Divisors.invertibleSheaf' (zeroScheme X L s) :=
  have _h1 := isIso_toDoubleDual_of_isInvertible L
  have _h2 := isIso_zeroSchemeIdealModuleHom L s hreg
  asIso (toDoubleDual L) ≪≫ dualMapIso (asIso (zeroSchemeIdealModuleHom L s)).symm

include hreg in
/-- Under `AlgebraicGeometry.invertibleSheafIsoZeroScheme` the section `s` becomes the canonical
section `1_{Z(s)}`. -/
theorem invertibleSheafIsoZeroScheme_section :
    Scheme.Modules.Hom.app (invertibleSheafIsoZeroScheme L s hreg).hom ⊤ s =
      (DCAG.Divisors.canonicalSection' (zeroScheme X L s)).val (op ⊤) :=
  have _h1 := isIso_toDoubleDual_of_isInvertible L
  have _h2 := isIso_zeroSchemeIdealModuleHom L s hreg
  toDoubleDual_dualMap_eq_canonicalSection L s (asIso (zeroSchemeIdealModuleHom L s)).inv
    (asIso (zeroSchemeIdealModuleHom L s)).inv_hom_id

end ZeroScheme

/-! ### The regular-section form -/

section RegularSection

variable (M : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] (t : M.sections)
  (ht : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t)

include ht in
/-- The isomorphism `M ≅ 𝒪_X(Z(t))` for an invertible module `M` and a regular global section `t`
([Stacks, Tag 01X0]). -/
def invertibleSheafIsoZeroSchemeOfIsRegularSection :
    M ≅ DCAG.Divisors.invertibleSheaf' (zeroScheme X M (t.eval (op ⊤))) :=
  invertibleSheafIsoZeroScheme M (t.eval (op ⊤))
    (injective_smul_res_of_isRegularSection M t ht)

include ht in
/-- The isomorphism `M ≅ 𝒪_X(Z(t))` carries the regular section `t` to the canonical section of
`𝒪_X(Z(t))` ([Stacks, Tag 01X0]). -/
theorem invertibleSheafIsoZeroSchemeOfIsRegularSection_section :
    Scheme.Modules.Hom.app
        (invertibleSheafIsoZeroSchemeOfIsRegularSection M t ht).hom ⊤ (t.eval (op ⊤)) =
      (DCAG.Divisors.canonicalSection' (zeroScheme X M (t.eval (op ⊤)))).val (op ⊤) :=
  invertibleSheafIsoZeroScheme_section M (t.eval (op ⊤))
    (injective_smul_res_of_isRegularSection M t ht)

end RegularSection

end AlgebraicGeometry

end
