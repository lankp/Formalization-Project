/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjF1Dehomogenization/Trivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.ProjF1Dehomogenization.UnitAlgebra
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjF1Dehomogenization.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjF1Dehomogenization.Universal
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The direct image of the structure sheaf as a graded algebra

Let `g : X ⟶ T` be a morphism of schemes. The sheaf of modules `g_*𝒪_X` on `T`, taken in every
degree with the multiplication of `𝒪_X`, is a sheaf of graded algebras. A ring homomorphism
`Γ(X, g⁻¹W) → B` gives a multiplicative family of maps from its homogeneous sections over `W` to
`B`. A morphism `ℒ ⟶ g_*𝒪_X` corresponds to a morphism `g^*ℒ ⟶ 𝒪_X`; so this graded algebra is the
target for the tensor algebra of an invertible sheaf that becomes trivial on `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.pushforwardUnit`: the sheaf of modules `g_*𝒪_X`.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.pushforwardUnitGradedAlgebra`: the graded algebra
  with `g_*𝒪_X` in every degree.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.pushforwardUnitDatum`: the multiplicative family
  given by a ring homomorphism out of `Γ(X, g⁻¹W)`.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjRepresentsF1
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.ProjF1Dehomogenization

universe u

section Pushforward

variable {X T : Scheme.{u}} (g : X ⟶ T)

/-! ### The direct image of the structure sheaf, as a sheaf of modules -/

/-- The direct image `g_*𝒪_X` of the structure sheaf, as a sheaf of modules on `T`. Its sections
over `W` are `Γ(X, g⁻¹W)`. -/
@[ega "II 1.1.1" "partial", sga "3 VIIA 1.1"]
def pushforwardUnit : T.Modules :=
  (Scheme.Modules.pushforward g).obj (SheafOfModules.unit X.ringCatSheaf)

/-- A section of `g_*𝒪_X` over `W`, regarded as an element of the ring `Γ(X, g⁻¹W)`. -/
def ofPushforwardUnit {W : T.Opensᵒᵖ} (x : (pushforwardUnit g).val.obj W) :
    X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ W.unop)) := x

/-- An element of `Γ(X, g⁻¹W)`, regarded as a section of `g_*𝒪_X` over `W`. -/
def toPushforwardUnit {W : T.Opensᵒᵖ}
    (x : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ W.unop))) : (pushforwardUnit g).val.obj W := x

/-- The two identifications of the sections of `g_*𝒪_X` over `W` with `Γ(X, g⁻¹W)` are inverse to
each other. -/
@[simp]
theorem ofPushforwardUnit_toPushforwardUnit {W : T.Opensᵒᵖ}
    (x : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ W.unop))) :
    ofPushforwardUnit g (toPushforwardUnit g x) = x :=
  rfl

/-- The two identifications of the sections of `g_*𝒪_X` over `W` with `Γ(X, g⁻¹W)` are inverse to
each other. -/
@[simp]
theorem toPushforwardUnit_ofPushforwardUnit {W : T.Opensᵒᵖ}
    (x : (pushforwardUnit g).val.obj W) :
    toPushforwardUnit g (ofPushforwardUnit g x) = x :=
  rfl

/-! ### The graded algebra which is the direct image in every degree -/

/-- The multiplication of `g_*𝒪_X`: over `W` it is the one of `Γ(X, g⁻¹W)`. -/
def pushforwardUnitMul :
    SheafOfModules.BilinearMap (pushforwardUnit g) (pushforwardUnit g) (pushforwardUnit g) where
  app W := (unitMul X.ringCatSheaf (isCommutativeRingSheaf_scheme X)).app (op (g ⁻¹ᵁ W.unop))
  map_smul_left W _ x y :=
    (unitMul X.ringCatSheaf (isCommutativeRingSheaf_scheme X)).map_smul_left
      (op (g ⁻¹ᵁ W.unop)) _ x y
  map_smul_right W _ x y :=
    (unitMul X.ringCatSheaf (isCommutativeRingSheaf_scheme X)).map_smul_right
      (op (g ⁻¹ᵁ W.unop)) _ x y
  naturality _ x y :=
    (unitMul X.ringCatSheaf (isCommutativeRingSheaf_scheme X)).naturality _ x y

/-- The product under `pushforwardUnitMul g` of two sections of `g_*𝒪_X` over `W` is their product
in `Γ(X, g⁻¹W)`. -/
@[simp]
theorem ofPushforwardUnit_pushforwardUnitMul_app (W : T.Opensᵒᵖ)
    (x y : (pushforwardUnit g).val.obj W) :
    ofPushforwardUnit g ((pushforwardUnitMul g).app W x y) =
      ofPushforwardUnit g x * ofPushforwardUnit g y :=
  rfl

/-- The unit section of `g_*𝒪_X`. -/
def pushforwardUnitOne : (pushforwardUnit g).sections :=
  PresheafOfModules.sectionsMk (M := (pushforwardUnit g).val)
    (fun _ ↦ toPushforwardUnit g 1)
    (by intro _ _ _; exact PresheafOfModules.unit_map_one X.ringCatSheaf.obj _)

/-- The section `pushforwardUnitOne g` over `W` is the unit of `Γ(X, g⁻¹W)`. -/
@[simp]
theorem ofPushforwardUnit_pushforwardUnitOne_eval (W : T.Opensᵒᵖ) :
    ofPushforwardUnit g ((pushforwardUnitOne g).eval W) = 1 :=
  rfl

/-- If a section `x` of `g_*𝒪_X` over `U` is the unit of `Γ(X, g⁻¹U)`, then `r • x` is the image of
`r ∈ Γ(T, U)` under `g`. The hypothesis on `x`, instead of `pushforwardUnitOne`, allows the lemma to
be applied to sections of a graded piece. -/
theorem ofPushforwardUnit_smul_of_eq_one (U : T.Opens) (r : Γ(T, U))
    (x : Γ(pushforwardUnit g, U)) (hx : ofPushforwardUnit g x = 1) :
    ofPushforwardUnit g (r • x) = (g.app U).hom r := by
  change (show X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) from (g.app U).hom r)
      * ofPushforwardUnit g x = _
  rw [hx, mul_one]

/-- The sheaf of graded algebras on `T` with `g_*𝒪_X` in every degree and the multiplication and
unit of `𝒪_X`. -/
def pushforwardUnitGradedAlgebra : SheafOfModules.GradedAlgebra.{u, u} T.ringCatSheaf where
  piece _ := pushforwardUnit g
  mul _ _ := pushforwardUnitMul g
  one := pushforwardUnitOne g
  mul_assoc i j k W x y z :=
    (unitGradedAlgebra X.ringCatSheaf (isCommutativeRingSheaf_scheme X)).mul_assoc i j k
      (op (g ⁻¹ᵁ W.unop)) x y z
  one_mul i W x :=
    (unitGradedAlgebra X.ringCatSheaf (isCommutativeRingSheaf_scheme X)).one_mul i
      (op (g ⁻¹ᵁ W.unop)) x
  mul_one i W x :=
    (unitGradedAlgebra X.ringCatSheaf (isCommutativeRingSheaf_scheme X)).mul_one i
      (op (g ⁻¹ᵁ W.unop)) x

/-- The degree-`n` piece of `pushforwardUnitGradedAlgebra g` is `g_*𝒪_X`, for every `n`. -/
@[simp]
theorem pushforwardUnitGradedAlgebra_piece (n : ℤ) :
    (pushforwardUnitGradedAlgebra g).piece n = pushforwardUnit g :=
  rfl

/-- The multiplicative family of maps out of the graded algebra `g_*𝒪_X` given by a ring
homomorphism `φ : Γ(X, g⁻¹W) → B`: it is `φ` in every degree. -/
def pushforwardUnitDatum {B : Type u} [CommRing B] {W : T.Opensᵒᵖ}
    (φ : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ W.unop)) →+* B) :
    GradedSectionAlgebraHom (pushforwardUnitGradedAlgebra g) W B where
  toFun _ := (φ : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ W.unop)) →+ B).comp
    (ofUnitHom X.ringCatSheaf (op (g ⁻¹ᵁ W.unop)))
  map_gmul _ _ _ _ := φ.map_mul _ _
  map_gone := φ.map_one

/-- In every degree `n`, `pushforwardUnitDatum g φ` sends a section `x` of `g_*𝒪_X` over `W` to
`φ x`, with `x` read in `Γ(X, g⁻¹W)`. -/
@[simp]
theorem pushforwardUnitDatum_toFun {B : Type u} [CommRing B] {W : T.Opensᵒᵖ}
    (φ : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ W.unop)) →+* B) (n : ℤ)
    (x : (pushforwardUnit g).val.obj W) :
    (pushforwardUnitDatum g φ).toFun n x = φ (ofPushforwardUnit g x) :=
  rfl

end Pushforward

end DCAG.AlgebraicGeometry.ProjF1Dehomogenization

end
