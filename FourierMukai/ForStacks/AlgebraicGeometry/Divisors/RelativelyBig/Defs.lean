/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinates
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFamilyDivisors

/-!
# Relatively big invertible modules and `ℚ`-Cartier divisors

Let $h \colon Y \to W$ be a proper morphism.  An invertible module `L` on `Y` is `h`-big if there is
an integer $n > 0$ such that, for every generic point $\eta$ of `W`, the global sections of
$L^{\otimes n}$ on the fibre $Y_\eta$ define a rational map to a projective space which is
generically finite onto its image.  A `ℚ`-Cartier divisor on a normal scheme is `h`-big if the sheaf
of a positive multiple is.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsGenericallyFinite`: generically finite morphisms.
* `AlgebraicGeometry.IsBigOverField`: the complete linear system of an invertible module on a scheme
  over a field is generically finite onto its image.
* `AlgebraicGeometry.IsRelativelyBigModule`: relatively big invertible modules.
* `AlgebraicGeometry.IsRelativelyBig`: relatively big `ℚ`-Cartier divisors.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.4 (2).
* [Mur25] T. Murayama, *Relative vanishing theorems for `ℚ`-schemes*, Definition 2.5.

## Tags

big divisor, linear system, rational map, generically finite
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism is generically finite if it is maximally dominating and finite over a dense open
subset of the target.  This is condition (i) of [Illusie, Laszlo, Orgogozo, *Travaux de Gabber*,
Exposé II, Proposition 1.1.7], with the hypothesis of that proposition that the morphism is
maximally dominating. -/
def Scheme.Hom.IsGenericallyFinite {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  IsMaximallyDominating f ∧ ∃ V : Y.Opens, Dense (V : Set Y) ∧ IsFinite (f ∣_ V)

/-- Let `L` be an invertible module on a scheme `X` over a field `k`.  Its complete linear system
defines a rational map $X \dashrightarrow \mathbf{P}(H^0(X, L))$ which is generically finite onto
its image: the elements of a basis of $H^0(X, L)$ generate `L` on a dense open subscheme `U`, and
the morphism $U \to \mathbf{P}(H^0(X, L))$ which they define is generically finite onto its
scheme-theoretic image.  In particular $H^0(X, L) \neq 0$.

Another basis changes the morphism by a linear automorphism of the projective space.  By the
equivalence of (i) and (ii) in [Illusie, Laszlo, Orgogozo, Exposé II, Proposition 1.1.7], another
dense open subscheme makes no difference. -/
def IsBigOverField {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] : Prop :=
  ∃ (U : X.Opens) (_ : Dense (U : Set X)) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) k (Stacks.Bertini.globalSections k f L))
    (hb : Stacks.ProjectiveFromSections.GeneratesStalks fun i ↦ pullbackGlobalSections U.ι L (b i)),
    (toProjectiveSpaceOfModule b _ hb (U.ι ≫ f)).toImage.IsGenericallyFinite

/-- Let $h \colon Y \to W$ be a morphism.  An invertible module `L` on `Y` is `h`-big if there is an
integer $n > 0$ such that, for every generic point `w` of `W` over which the fibre is not empty, the
complete linear system of $L^{\otimes n}$ on the fibre defines a rational map which is generically
finite onto its image ([Mur25, Definition 2.5 (iv)]).  On an empty fibre there is no condition.  In
the source `h` is proper and maximally dominating; the condition does not use this. -/
def IsRelativelyBigModule {Y W : Scheme.{u}} (h : Y ⟶ W) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] : Prop :=
  ∃ n > 0, ∀ w ∈ genericPoints W, Nonempty (h.fiber w) →
    let N : Y.Modules :=
      Stacks.SheafOfModules.Invertible.tensorPower Y.presheaf Y.ringCatSheaf.2 L (n : ℕ)
    haveI : Stacks.Ample.IsInvertibleModule Y N :=
      Stacks.SheafOfModules.Invertible.tensorPower_isInvertible Y.presheaf Y.ringCatSheaf.2 L _
    IsBigOverField (k := W.residueField w) (h.fiberToSpecResidueField w)
      ((Scheme.Modules.pullback (h.fiberι w)).obj N)

/-- **Definition 9.4 (2)** (`def:vanishing-morphisms`), `h`-big divisors: a `ℚ`-Cartier divisor `D`
such that $\mathcal{O}_Y(rD)$ is `h`-big for some integer $r > 0$ for which $rD$ is Cartier.  Here
`E` is the divisor $rD$ with integral coefficients.

Source statement: "Let $h\colon Y \to W$ be a proper morphism.  For a $\mathbb{Q}$-Cartier divisor
on $Y$, the notions $h$-nef and $h$-big are those of [Murayama, Definition 2.5]."

The notion `h`-nef is `AlgebraicGeometry.IsRelativelyNef`.  The condition does not use that `h` is
proper. -/
@[paper Lan26m "def:vanishing-morphisms" "(2, big)"]
def IsRelativelyBig {Y W : Scheme.{u}} [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (D : AlgebraicCycle Y ℚ) : Prop :=
  ∃ (r : ℕ) (E : AlgebraicCycle Y ℤ) (_ : 0 < r) (_ : E.toRat = r • D) (_ : E.IsLocallyPrincipal)
    (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (divisorSheaf E)),
    IsRelativelyBigModule h (divisorSheaf E)

end AlgebraicGeometry
