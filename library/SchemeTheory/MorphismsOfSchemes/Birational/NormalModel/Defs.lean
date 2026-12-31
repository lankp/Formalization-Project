/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Preliminaries.Tags.Attribute
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.LocalSubring
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated
import SchemeTheory.MorphismsOfSchemes.Birational.Dominant

/-!
# Normal models of a scheme

A model of a scheme `X` is a normal integral scheme `V` with a proper birational morphism
`ρ : V ⟶ X`.  The local rings of all models of `X` are subrings of the function field of `X`.
A prime divisor is given by its generic point.

## Main definitions

* `AlgebraicGeometry.NormalModel`: the category of models of `X`.
* `AlgebraicGeometry.NormalModel.localSubring`: the local ring of a model at a point, as a subring
  of the function field of `X`.
* `AlgebraicGeometry.NormalModel.center`: the center on `X` of a prime divisor of a model.
* `AlgebraicGeometry.NormalModel.IsExceptionalOverBase`: the prime divisors exceptional over `X`.
* `AlgebraicGeometry.NormalModel.IsBirationalTransform`: a prime divisor of a model is the
  birational transform of a prime divisor of another one.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definitions 10.3
  and 10.7.

## Tags

normal model, birational morphism, prime divisor, birational transform
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

variable (X) in
/-- The schemes over `X` that are models of `X`: the normal integral schemes `V` with a proper
birational morphism `ρ : V ⟶ X`. -/
def isNormalModel : ObjectProperty (Over X) := fun V ↦
  IsNormal V.left ∧ IsIntegral V.left ∧ IsProper V.hom ∧ IsBirational V.hom

variable (X) in
/-- **Definition 10.3** (`def:klt-models-model`): the category of models of `X`.  A model is a
normal integral scheme `V` with a proper birational morphism `ρ : V ⟶ X`, and a morphism of models
is a morphism over `X`.

Source statement: "A \textbf{model} is a normal integral scheme $V$ together with a proper
birational morphism $\rho\colon V \to X$. By a \textbf{morphism of models} we mean a morphism over
$X$. [...] The symbol $K_V$ always denotes the canonical divisor associated with
$\rho^!\omega^\bullet_X$ and $s$."

For a dualizing complex `ω` with `hω : IsDualizingComplex ω.obj` and a rational section `s` of it,
the divisor $K_V$ is `AlgebraicGeometry.canonicalDivisor V.ρ V.isBirational hω s`.

Here `X` is an arbitrary scheme.  `NormalModel` is an abbreviation so that its category structure is
that of the full subcategory of the schemes over `X`. -/
@[paper Lan26m "def:klt-models-model"]
abbrev NormalModel : Type (u + 1) := (isNormalModel X).FullSubcategory

namespace NormalModel

/-- The underlying scheme of a model.  It is an abbreviation so that the instances for schemes
apply. -/
abbrev scheme (V : NormalModel X) : Scheme.{u} := V.obj.left

/-- The structure morphism `ρ : V ⟶ X` of a model.  It is an abbreviation so that the instances for
morphisms of schemes apply. -/
abbrev ρ (V : NormalModel X) : V.scheme ⟶ X := V.obj.hom

/-- The morphism of schemes underlying a morphism of models.  It is an abbreviation so that the
instances for morphisms of schemes apply. -/
abbrev Hom.scheme {V' V : NormalModel X} (ψ : V' ⟶ V) : V'.scheme ⟶ V.scheme := ψ.hom.left

instance (V : NormalModel X) : IsNormal V.scheme := V.property.1

instance (V : NormalModel X) : IsIntegral V.scheme := V.property.2.1

instance (V : NormalModel X) : IsProper V.ρ := V.property.2.2.1

instance (V : NormalModel X) : IsDominant V.ρ := IsBirational.isDominant V.property.2.2.2

instance [IsNoetherian X] (V : NormalModel X) : IsNoetherian V.scheme where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian V.ρ
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace V.ρ

/-- **Definition 10.7** (`def:klt-models-transforms`), the center of the prime divisor of `V` with
generic point `y`: the closure of `ρ(y)`.

Source statement: "The \textbf{center} of $P$ is the closure of $\rho(\eta)$ in $X$." -/
@[paper Lan26m "def:klt-models-transforms" "(center)"]
def center (V : NormalModel X) (y : V.scheme) : Closeds X := ⟨closure {V.ρ y}, isClosed_closure⟩

/-- **Definition 10.7** (`def:klt-models-transforms`): the prime divisor of `V` with generic point
`y` is exceptional over `X` if `ρ(y)` has codimension at least two in `X`.

Source statement: "We say that $P$ is \textbf{exceptional over $X$} if $\rho(\eta)$ has codimension
at least two in $X$." -/
@[paper Lan26m "def:klt-models-transforms" "(exceptional)"]
def IsExceptionalOverBase (V : NormalModel X) (y : V.scheme) : Prop :=
  coheight y = 1 ∧ 2 ≤ coheight (V.ρ y)

section Integral

variable [IsIntegral X]

/-- The local ring of a model `V` at a point `y`, as a subring of the function field of `X`.  It is
an abbreviation of the notion for a morphism of integral schemes. -/
noncomputable abbrev localSubring (V : NormalModel X) (y : V.scheme) : Subring X.functionField :=
  V.ρ.localSubring y

/-- **Definition 10.7** (`def:klt-models-transforms`), prime divisors: the prime divisor of `V'`
with generic point `y'` is the birational transform of the prime divisor of `V` with generic point
`y` if the local rings at `y'` and `y` are the same subring of the function field of `X`.

Source statement: "Consider a prime divisor $P^\prime$ of a model $V^\prime$. Then $P^\prime$ is the
\textbf{birational transform} of $P$ if the local rings of $V^\prime$ and $V$ at the generic points
of $P^\prime$ and $P$ are the same subring of $K$." -/
@[paper Lan26m "def:klt-models-transforms" "(prime divisors)"]
structure IsBirationalTransform {V V' : NormalModel X} (y : V.scheme) (y' : V'.scheme) : Prop where
  /-- The point `y` is the generic point of a prime divisor. -/
  coheight_eq_one : coheight y = 1
  /-- The point `y'` is the generic point of a prime divisor. -/
  coheight_eq_one' : coheight y' = 1
  /-- The local rings at `y` and `y'` are the same subring of the function field of `X`. -/
  localSubring_eq : V.localSubring y = V'.localSubring y'

end Integral

end NormalModel

end AlgebraicGeometry
