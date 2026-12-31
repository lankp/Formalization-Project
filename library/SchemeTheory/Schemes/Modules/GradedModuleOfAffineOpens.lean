/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.BilinearMapOfBasis
public import Preliminaries.ModulesOnSites.Sheaf.GradedFiniteType

/-!
# A graded module on a scheme from actions on the affine opens

Let $X$ be a scheme, $\mathcal{A}$ a graded algebra of $\mathcal{O}_X$-modules and
$\mathcal{M}_n$, $n \in \mathbb{Z}$, sheaves of $\mathcal{O}_X$-modules.  Actions
$\Gamma(U, \mathcal{M}_n) \times \Gamma(U, \mathcal{A}_i) \to \Gamma(U, \mathcal{M}_{n+i})$ for
the affine open subsets $U$, which are bilinear, associative and unital and commute with the
restriction to the principal open subsets of $U$, glue to a graded module over $\mathcal{A}$ with
pieces $\mathcal{M}_n$.

## Main definitions

* `SheafOfModules.GradedModule.ofAffineOpens`: the graded module.

## Main results

* `SheafOfModules.GradedModule.ofAffineOpens_smul`: over an affine open subset the action is the
  given one.

## Implementation notes

The graded modules are AxiomMath's `SheafOfModules.GradedModule`, over AxiomMath's
`SheafOfModules.GradedAlgebra`; they are right modules.  The actions on the affine open subsets
are indexed by the degree $m$ of the product together with an equality $n + i = m$, so that the
associativity and the unit law are equalities of sections.

## Tags

scheme, graded module, gluing
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

noncomputable section

namespace SheafOfModules

section Affine

variable {X : Scheme.{u}} {M N P : SheafOfModules.{u} X.ringCatSheaf}
  {b : ∀ U : X.affineOpens,
    M.val.obj (op U.1) →+ N.val.obj (op U.1) →+ P.val.obj (op U.1)}

variable
  (hb : ∀ (U : X.affineOpens) (s : Γ(X, U)) (x : M.val.obj (op U.1)) (y : N.val.obj (op U.1)),
    P.resSection (X.basicOpen_le s) (b U x y) =
      b ⟨X.basicOpen s, U.2.basicOpen s⟩ (M.resSection (X.basicOpen_le s) x)
        (N.resSection (X.basicOpen_le s) y))
include hb

/-- Biadditive maps on the sections over the affine open subsets of a scheme which commute with
the restriction from an affine open subset to its principal open subsets agree on the intersection
of two affine open subsets $U$ and $V$: this intersection is covered by open subsets which are
principal in both, and over such a subset both maps restrict to the map attached to it. -/
theorem resSection_inf_affineOpens (U V : X.affineOpens) (x : M.val.obj (op U.1))
    (y : N.val.obj (op U.1)) (x' : M.val.obj (op V.1)) (y' : N.val.obj (op V.1))
    (hx : M.resSection (inf_le_left : U.1 ⊓ V.1 ≤ U.1) x =
      M.resSection (inf_le_right : U.1 ⊓ V.1 ≤ V.1) x')
    (hy : N.resSection (inf_le_left : U.1 ⊓ V.1 ≤ U.1) y =
      N.resSection (inf_le_right : U.1 ⊓ V.1 ≤ V.1) y') :
    P.resSection (inf_le_left : U.1 ⊓ V.1 ≤ U.1) (b U x y) =
      P.resSection (inf_le_right : U.1 ⊓ V.1 ≤ V.1) (b V x' y') := by
  choose f g hfg hf using fun p : (U.1 ⊓ V.1 : X.Opens) ↦
    exists_basicOpen_le_affine_inter U.2 V.2 p.1 p.2
  have hW (p) : X.basicOpen (f p) ≤ U.1 ⊓ V.1 :=
    le_inf (X.basicOpen_le _) ((hfg p).le.trans (X.basicOpen_le _))
  refine DCAG.BasisRestriction.moduleSheafSection_ext_of_cover P (fun p ↦ X.basicOpen (f p)) hW
    (fun p hp ↦ ⟨⟨p, hp⟩, hf _⟩) _ _ fun p ↦ ?_
  have key : ∀ (D : X.affineOpens) (hD : D.1 ≤ V.1), X.basicOpen (g p) = D.1 →
      P.resSection hD (b V x' y') = b D (M.resSection hD x') (N.resSection hD y') := by
    rintro ⟨D, hD'⟩ hD rfl
    exact hb V _ _ _
  refine (P.resSection_resSection inf_le_left (hW p) _).trans ?_
  refine ((hb U (f p) x y).trans ?_).trans (P.resSection_resSection inf_le_right (hW p) _).symm
  refine Eq.trans ?_ (key ⟨_, U.2.basicOpen (f p)⟩ ((hW p).trans inf_le_right) (hfg p).symm).symm
  have hx' := congrArg (M.resSection (hW p)) hx
  have hy' := congrArg (N.resSection (hW p)) hy
  rw [resSection_resSection, resSection_resSection] at hx' hy'
  exact congrArg₂ (fun u v ↦ b ⟨_, U.2.basicOpen (f p)⟩ u v) hx' hy'

/-- Biadditive maps on the sections over the affine open subsets of a scheme which commute with
the restriction from an affine open subset to its principal open subsets commute with the
restriction to every smaller affine open subset. -/
theorem isBilinearCompatible_affineOpens :
    IsBilinearCompatible M N P (fun U : X.affineOpens ↦ U.1) b := by
  intro U V h x y
  have H := resSection_inf_affineOpens hb U V x y (M.resSection h x) (N.resSection h y)
    (resSection_resSection ..).symm (resSection_resSection ..).symm
  have H' := congrArg (P.resSection (le_inf h le_rfl : V.1 ≤ U.1 ⊓ V.1)) H
  rw [resSection_resSection, resSection_resSection] at H'
  exact H'.trans (P.resSection_self _ _)

end Affine

namespace GradedModule

variable {X : Scheme.{u}} {A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf}
  {M : ℤ → SheafOfModules.{u} X.ringCatSheaf}
  (act : ∀ n i m : ℤ, n + i = m → ∀ U : X.affineOpens,
    (M n).val.obj (op U.1) →+ (A.piece i).val.obj (op U.1) →+ (M m).val.obj (op U.1))
  (act_smul_left : ∀ n i m h U (r : X.ringCatSheaf.obj.obj (op U.1)) x y,
    act n i m h U (r • x) y = r • act n i m h U x y)
  (act_smul_right : ∀ n i m h U (r : X.ringCatSheaf.obj.obj (op U.1)) x y,
    act n i m h U x (r • y) = r • act n i m h U x y)
  (act_res : ∀ n i m h (U : X.affineOpens) (s : Γ(X, U)) x y,
    (M m).resSection (X.basicOpen_le s) (act n i m h U x y) =
      act n i m h ⟨X.basicOpen s, U.2.basicOpen s⟩ ((M n).resSection (X.basicOpen_le s) x)
        ((A.piece i).resSection (X.basicOpen_le s) y))
  (act_mul : ∀ n i j m l (h : n + i = m) (h' : m + j = l) U x y z,
    act m j l h' U (act n i m h U x y) z =
      act n (i + j) l ((add_assoc n i j).symm.trans (h ▸ h')) U x ((A.mul i j).app (op U.1) y z))
  (act_one : ∀ n U x, act n 0 n (add_zero n) U x (A.one.eval (op U.1)) = x)

/-- The bilinear maps $\mathcal{M}_n \times \mathcal{A}_i \to \mathcal{M}_m$, $n + i = m$, glued
from the actions on the affine open subsets. -/
def bilinearMapOfAffineOpens (n i m : ℤ) (h : n + i = m) : BilinearMap (M n) (A.piece i) (M m) :=
  bilinearMapOfBasis (by simpa using X.isBasis_affineOpens)
    (isBilinearCompatible_affineOpens (act_res n i m h)) (act_smul_left n i m h)
    (act_smul_right n i m h)

local notation "β" => bilinearMapOfAffineOpens act act_smul_left act_smul_right act_res

/-- Over an affine open subset the glued bilinear map
$\mathcal{M}_n \times \mathcal{A}_i \to \mathcal{M}_m$, $n + i = m$, is the given action. -/
theorem bilinearMapOfAffineOpens_app (n i m : ℤ) (h : n + i = m) (U : X.affineOpens)
    (x : (M n).val.obj (op U.1)) (y : (A.piece i).val.obj (op U.1)) :
    (β n i m h).app (op U.1) x y = act n i m h U x y :=
  bilinearMapOfBasis_app (U := fun U : X.affineOpens ↦ U.1) _ _ _ _ U x y

/-- Let $U$ be an affine open subset contained in an open subset $W$. The restriction to $U$ of the
glued product of sections $x$ and $y$ over $W$ is the given action over $U$ on the restrictions of
$x$ and $y$. -/
theorem resSection_bilinearMapOfAffineOpens_app (n i m : ℤ) (h : n + i = m) {W : X.Opens}
    (U : X.affineOpens) (hU : U.1 ≤ W) (x : (M n).val.obj (op W))
    (y : (A.piece i).val.obj (op W)) :
    (M m).resSection hU ((β n i m h).app (op W) x y) =
      act n i m h U ((M n).resSection hU x) ((A.piece i).resSection hU y) :=
  ((β n i m h).naturality (homOfLE hU).op x y).trans (bilinearMapOfAffineOpens_app _ _ _ _ ..)

/-- Two sections of a sheaf of modules on a scheme which agree on the affine open subsets are
equal. -/
theorem section_ext_affineOpens (N : SheafOfModules.{u} X.ringCatSheaf) {W : X.Opens}
    (s t : N.val.obj (op W))
    (h : ∀ (U : X.affineOpens) (hU : U.1 ≤ W), N.resSection hU s = N.resSection hU t) : s = t :=
  DCAG.BasisRestriction.moduleSheafSection_ext_onBasis N (fun U : X.affineOpens ↦ U.1)
    (by simpa using X.isBasis_affineOpens) s t h

include act_mul in
/-- If the given actions over the affine open subsets are associative, so are the glued bilinear
maps: $(x \cdot y) \cdot z = x \cdot (y z)$ for sections $x$ of $\mathcal{M}_n$, $y$ of
$\mathcal{A}_i$ and $z$ of $\mathcal{A}_j$ over any open subset. -/
theorem bilinearMapOfAffineOpens_mul (n i j m l : ℤ) (h : n + i = m) (h' : m + j = l)
    (W : X.Opens) (x : (M n).val.obj (op W)) (y : (A.piece i).val.obj (op W))
    (z : (A.piece j).val.obj (op W)) :
    (β m j l h').app (op W) ((β n i m h).app (op W) x y) z =
      (β n (i + j) l ((add_assoc n i j).symm.trans (h ▸ h'))).app (op W) x
        ((A.mul i j).app (op W) y z) :=
  section_ext_affineOpens _ _ _ fun U hU ↦ by
    rw [resSection_bilinearMapOfAffineOpens_app, resSection_bilinearMapOfAffineOpens_app,
      resSection_bilinearMapOfAffineOpens_app, act_mul]
    exact congrArg _ ((A.mul i j).naturality (homOfLE hU).op y z).symm

include act_one in
/-- If the unit of $\mathcal{A}$ acts as the identity for the given actions over the affine open
subsets, it does so for the glued bilinear maps: $x \cdot 1 = x$ for a section $x$ of
$\mathcal{M}_n$ over any open subset. -/
theorem bilinearMapOfAffineOpens_one (n : ℤ) (W : X.Opens) (x : (M n).val.obj (op W)) :
    (β n 0 n (add_zero n)).app (op W) x (A.one.eval (op W)) = x :=
  section_ext_affineOpens _ _ _ fun U hU ↦ by
    rw [resSection_bilinearMapOfAffineOpens_app]
    refine Eq.trans (congrArg _ ?_) (act_one n U _)
    exact PresheafOfModules.sections_property A.one (homOfLE hU).op

/-- Let $\mathcal{A}$ be a graded algebra of modules on a scheme $X$ and $\mathcal{M}_n$,
$n \in \mathbb{Z}$, sheaves of modules.  Actions $\Gamma(U, \mathcal{M}_n) \times
\Gamma(U, \mathcal{A}_i) \to \Gamma(U, \mathcal{M}_{n+i})$ for the affine open subsets $U$ which
are bilinear, associative and unital and commute with the restriction to $D(s)$ for every
$s \in \Gamma(U, \mathcal{O}_X)$ glue to a graded module over $\mathcal{A}$ with pieces
$\mathcal{M}_n$.  The graded module is AxiomMath's `SheafOfModules.GradedModule`, the notion in
which finite type is `SheafOfModules.GradedModule.IsFiniteType`. -/
def ofAffineOpens : GradedModule.{u, u, u} A where
  piece := M
  smul n i W := (β n i (n + i) rfl).app W
  smul_smul_left n i W r x y := (β n i (n + i) rfl).map_smul_left W r x y
  smul_smul_right n i W r x y := (β n i (n + i) rfl).map_smul_right W r x y
  smul_naturality n i _ _ f x y := (β n i (n + i) rfl).naturality f x y
  smul_mul n i j W x y z := by
    have key : ∀ l (h : n + (i + j) = l) (h' : n + i + j = l),
        HEq ((β (n + i) j (n + i + j) rfl).app W ((β n i (n + i) rfl).app W x y) z)
          ((β n (i + j) l h).app W x ((A.mul i j).app W y z)) := by
      rintro _ h rfl
      exact heq_of_eq (bilinearMapOfAffineOpens_mul act act_smul_left act_smul_right act_res
        act_mul n i j _ _ rfl rfl W.unop x y z)
    exact key _ rfl (add_assoc n i j)
  smul_one n W x := by
    have key : ∀ l (h : n + 0 = l), HEq ((β n 0 l h).app W x (A.one.eval W)) x := by
      intro l h
      obtain rfl : n = l := (add_zero n).symm.trans h
      exact heq_of_eq (bilinearMapOfAffineOpens_one act act_smul_left act_smul_right act_res
        act_one n W.unop x)
    exact key _ rfl

/-- The piece of degree $n$ of the graded module glued from actions on the affine open subsets is
$\mathcal{M}_n$. -/
theorem ofAffineOpens_piece (n : ℤ) :
    (ofAffineOpens act act_smul_left act_smul_right act_res act_mul act_one).piece n = M n :=
  rfl

/-- Over an affine open subset, the action of `SheafOfModules.GradedModule.ofAffineOpens` is the
given one. -/
theorem ofAffineOpens_smul (n i : ℤ) (U : X.affineOpens) (x : (M n).val.obj (op U.1))
    (y : (A.piece i).val.obj (op U.1)) :
    (ofAffineOpens act act_smul_left act_smul_right act_res act_mul act_one).smul n i (op U.1)
      x y = act n i (n + i) rfl U x y :=
  bilinearMapOfAffineOpens_app act act_smul_left act_smul_right act_res n i _ rfl U x y

/-- If the action of the sections of degree $i$ on a section of degree $n$ of a graded module is
given by maps which are defined for every degree $l$ of the product, then so is the action
`SheafOfModules.GradedModule.smulSection` with the product in a given degree. -/
theorem smulSection_eq_of_smul_eq {M : GradedModule.{u, u, u} A} {n : ℤ} {U : X.Opensᵒᵖ}
    (act : ∀ i l, (M.piece n).val.obj U → (A.piece i).val.obj U → (M.piece l).val.obj U)
    (h : ∀ i x y, M.smul n i U x y = act i (n + i) x y) {l : ℤ} (x y) :
    M.smulSection l x y = act (l - n) l x y := by
  have key : ∀ i (h' : n + i = l) (y), SheafOfModules.castHom M.piece h' U (M.smul n i U x y) =
      act i l x y := by
    rintro i rfl y
    exact h i x y
  exact key _ _ y

end GradedModule

end SheafOfModules
