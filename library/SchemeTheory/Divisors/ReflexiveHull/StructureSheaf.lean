/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveHull/StructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Reflexive.DoubleDual

/-!
# The structure sheaf is reflexive

The dual `𝒪_X^∨ = SheafHom(𝒪_X, 𝒪_X)` of the structure sheaf of a scheme is a copy of `𝒪_X`: a
local endomorphism of `𝒪_U` is multiplication by its value at `1`.  Consequently the canonical
map `𝒪_X ⟶ 𝒪_X^∨∨` is an isomorphism, so the structure sheaf is reflexive.

Neither integrality nor local Noetherianity of `X` is used; the result holds for an arbitrary
scheme.  This is the input "`𝒪_X` is reflexive" that [Stacks, Tag
0AY4](https://stacks.math.columbia.edu/tag/0AY4) needs in order to conclude that the dual of a
coherent module is reflexive.  The Stacks Project obtains it from the affine-local criterion of
Tag 0AY0; here it is proved directly from the defining formula of the dual, so no affine-local
comparison of `SheafHom` with an algebraic `Hom` module is involved.

## Main definitions

* `unitModule X`: the structure sheaf of `X` as a module over itself, at the type `X.Modules`.
* `oneSection X U`: the unit of `Γ(X, U)`, as a local section of `𝒪_X`.
* `unitFunctional X U`: the identity endomorphism of `𝒪_U`, as a local section of `𝒪_X^∨`.
* `dualDualUnit X`: evaluation at the identity functional, a morphism `𝒪_X^∨∨ ⟶ 𝒪_X`.

## Main results

* `eq_smul_unitFunctional`: a local functional on the structure sheaf is the multiple of the
  identity functional by its own value at `1`.  This is what makes `𝒪_X^∨` a copy of `𝒪_X`.

## Implementation notes

The dual is `DCAG.AlgebraicGeometry.ReflexiveModules.dualSheaf`, whose sections over `U` are
the morphisms `𝒪_U ⟶ 𝒪_U` of `𝒪_U`-modules over the slice site, so `unitFunctional` is literally
an identity morphism and `dualPairing_unitFunctional` holds by definitional unfolding.

Reflexivity is proved by exhibiting a two-sided inverse of `toDoubleDual` rather than by
constructing the isomorphism `𝒪_X^∨ ≅ 𝒪_X` and transporting along it.  That avoids building the
multiplication morphism `𝒪_X ⟶ 𝒪_X^∨` as a morphism of sheaves of modules: only its value
formula is needed, and that is `eq_smul_unitFunctional`.

`unitModule` is an `abbrev`, and is load-bearing rather than cosmetic.
`Γ(SheafOfModules.unit (structureSheaf X.sheaf), U)` and `Γ(X, U)` are the same type, but
`structureSheaf X.sheaf` elaborates at `TopCat.Sheaf RingCat X.toPresheafedSpace` rather than at
`Sheaf (Opens.grothendieckTopology X) RingCat`, so without the `X.Modules` ascription neither the
`.presheaf` projection nor the module structure on sections is found by instance search.

## References

* [Stacks Project, Tag 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
* [Stacks Project, Tag 0AY0](https://stacks.math.columbia.edu/tag/0AY0)
* [Stacks Project, Tag 0AY4](https://stacks.math.columbia.edu/tag/0AY4)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

variable {X : Scheme.{u}}

/-- The structure sheaf of a scheme, as a module over itself, at the type `X.Modules`. -/
public noncomputable abbrev unitModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit (structureSheaf X.sheaf)

/-- The value of a local functional on a restricted section is the restriction of its value at
the terminal object of the slice site. -/
public theorem dualPairing_map_section (F : X.Modules) {U : X.Opens} (t : Γ(dualSheaf F, U))
    (W : Over U) (y : Γ(F, U)) :
    dualPairing F t W (F.presheaf.map W.hom.op y) =
      X.presheaf.map W.hom.op (evalAt F t y) := by
  have h := dualPairing_naturality F t
    (Over.homMk W.hom (Subsingleton.elim _ _) : W ⟶ Over.mk (𝟙 U)) y
  simp only [Over.homMk_left] at h
  exact h

variable (X) in
/-- The unit of `Γ(X, U)`, as a local section of the structure sheaf viewed as a module over
itself. -/
public noncomputable def oneSection (U : X.Opens) : Γ(unitModule X, U) := (1 : Γ(X, U))

variable (X) in
/-- The unit section restricts to the unit section. -/
@[simp] public theorem map_oneSection {U V : X.Opens} (i : V ⟶ U) :
    (unitModule X).presheaf.map i.op (oneSection X U) = oneSection X V :=
  map_one (X.presheaf.map i.op).hom

variable (X) in
/-- The identity endomorphism of `𝒪_U`, as a local section of the dual `𝒪_X^∨` over `U`. -/
public noncomputable def unitFunctional (U : X.Opens) : Γ(dualSheaf (unitModule X), U) :=
  𝟙 ((restrFun X.sheaf.obj U).obj (unitModule X).val)

variable (X) in
/-- The identity functional takes every local section to itself. -/
@[simp] public theorem dualPairing_unitFunctional (U : X.Opens) (W : Over U)
    (x : Γ(unitModule X, W.left)) :
    dualPairing (unitModule X) (unitFunctional X U) W x = x :=
  rfl

/-- A local functional is linear over the sections of `𝒪_X` on the slice site. -/
private theorem dualPairing_smul_section (F : X.Modules) {U : X.Opens} (t : Γ(dualSheaf F, U))
    (W : Over U) (a : Γ(X, W.left)) (y : Γ(F, W.left)) :
    dualPairing F t W (a • y) = a * dualPairing F t W y :=
  (t.app (op W)).hom.map_smul a y

variable (X) in
/-- A local functional on the structure sheaf is multiplication by its value at `1`. -/
public theorem dualPairing_unit {U : X.Opens} (t : Γ(dualSheaf (unitModule X), U))
    (W : Over U) (x : Γ(X, W.left)) :
    dualPairing (unitModule X) t W x =
      x * dualPairing (unitModule X) t W (oneSection X W.left) :=
  have e : (x • oneSection X W.left : Γ(unitModule X, W.left)) = x := mul_one x
  (congrArg (dualPairing (unitModule X) t W) e).symm.trans
    (dualPairing_smul_section _ t W x _)

/-- The value of a local functional at a section restricting from the base is the restriction of
its value at the base section. -/
private theorem dualPairing_eq_of_map (F : X.Modules) {U : X.Opens} (t : Γ(dualSheaf F, U))
    (W : Over U) {y : Γ(F, U)} {y' : Γ(F, W.left)} (h : F.presheaf.map W.hom.op y = y') :
    dualPairing F t W y' = X.presheaf.map W.hom.op (evalAt F t y) :=
  h ▸ dualPairing_map_section F t W y

variable (X) in
/-- The value of a functional on the structure sheaf at the unit section, over an object of the
slice site, is the restriction of its value at the unit section over the base. -/
public theorem dualPairing_oneSection {U : X.Opens} (t : Γ(dualSheaf (unitModule X), U))
    (W : Over U) :
    dualPairing (unitModule X) t W (oneSection X W.left) =
      X.presheaf.map W.hom.op (evalAt (unitModule X) t (oneSection X U)) :=
  dualPairing_eq_of_map _ t W (map_oneSection X W.hom)

variable (X) in
/-- **A functional on the structure sheaf is a multiple of the identity functional**, by its own
value at `1`.  This is the section-level form of the identification `𝒪_X^∨ = 𝒪_X`. -/
public theorem eq_smul_unitFunctional {U : X.Opens} (t : Γ(dualSheaf (unitModule X), U)) :
    t = evalAt (unitModule X) t (oneSection X U) • unitFunctional X U := by
  refine dualPairing_ext (F := unitModule X) (fun W x => ?_)
  rw [dualPairing_smul, dualPairing_unitFunctional, dualPairing_unit X t W x,
    dualPairing_oneSection X t W]
  exact mul_comm _ _

end DCAG.AlgebraicGeometry.ReflexiveModules

end
