/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFlatBaseChangeEqualizer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# Sections of a direct image over an étale chart as an equalizer

Let $f \colon X \to Y$ be a morphism of algebraic spaces, $V$ an étale chart of $Y$ and $U$ an étale
chart of $X$ with a surjective morphism $U \to X \times_Y V$. For a module $F$ on $X$, the map
$(f_*F)(V) \to F(U)$ is injective. Its image is the set of the sections with equal restrictions to a
chart $R'$ which maps onto $U \times_{X \times_Y V} U$.

## Main results

* `AlgebraicGeometry.Space.injective_modulePushforwardCounitApp`: the map is injective.
* `AlgebraicGeometry.Space.exists_modulePushforwardCounitApp_eq`: its image.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- The map $(f_*F)(V) \to F(U)$ in terms of the right Kan extension of $F$ to the spaces-étale
site. -/
private theorem modulePushforwardCounitApp_eq_ran (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (e : ChartDiagram B S hS X.1 Y.1 f.hom)
    (x : ((modulePushforward B S hS f).obj F).val.obj (op e.V)) :
    modulePushforwardCounitApp B S hS f F e x =
      ((comparisonAdjunction B S hS X).counit.app (moduleSetSheaf B S hS X F)).hom.app (op e.U)
        (((smallEtaleComparisonRan B S hS X).obj (moduleSetSheaf B S hS X F)).obj.map
          (chartLift B S hS f e).op
          (((smallEtaleDirectImageRanIso B S hS f).hom.app
            (moduleSetSheaf B S hS X F)).hom.app (op e.V) x)) := rfl

/-- An isomorphism of sheaves of sets is bijective on sections. -/
private theorem bijective_sheaf_hom_app {C : Type*} [Category C] {J : GrothendieckTopology C}
    {G H : Sheaf J (Type u)} (φ : G ⟶ H) [IsIso φ] (U : Cᵒᵖ) :
    Function.Bijective (φ.hom.app U) := by
  have : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf J _).map φ))
  rw [← isIso_iff_bijective]
  infer_instance

/-- The restriction to étale charts of the right Kan extension of a sheaf to the spaces-étale site
is the sheaf. -/
private theorem bijective_comparisonAdjunction_counit
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    Function.Bijective (((comparisonAdjunction B S hS X).counit.app G).hom.app U) :=
  bijective_sheaf_hom_app _ U

/-- The sections of a direct image are those of its description by the right Kan extension. -/
private theorem bijective_smallEtaleDirectImageRanIso (f : X ⟶ Y)
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : (SmallEtale B S hS Y.1)ᵒᵖ) :
    Function.Bijective (((smallEtaleDirectImageRanIso B S hS f).hom.app G).hom.app V) :=
  bijective_sheaf_hom_app _ V

/-- Let $q \colon U \to V$ be a surjective morphism in the spaces-étale site and $R = U \times_V U$
with projections $t$ and $s$. A section over $U$ with equal pullbacks along $t$ and $s$ comes from a
section over $V$. -/
private theorem exists_map_eq_of_isSurjective {Q : Sheaf (SpacesEtale.topology B S hS X) (Type u)}
    {U V R : SpacesEtale B S hS X} {q : U ⟶ V} {t s : R ⟶ U}
    (hq : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map q).hom)
    (hR : IsPullback t s q q) (y : Q.obj.obj (op U)) (hy : Q.obj.map t.op y = Q.obj.map s.op y) :
    ∃ z, Q.obj.map q.op z = y := by
  have hw : Q.obj.map q.op ≫ Q.obj.map t.op = Q.obj.map q.op ≫ Q.obj.map s.op :=
    (Q.obj.map_comp _ _).symm.trans ((congrArg (fun m ↦ Q.obj.map m.op) hR.w).trans
      (Q.obj.map_comp _ _))
  have hlim := isLimitForkOfSurjectiveSingleton B S hS Q.obj Q.property hq hR hw
  let fk : Fork (Q.obj.map t.op) (Q.obj.map s.op) :=
    Fork.ofι (P := PUnit.{u + 1}) (TypeCat.ofHom fun _ ↦ y) (by ext; exact hy)
  exact ⟨hlim.lift fk PUnit.unit,
    ConcreteCategory.congr_hom (hlim.fac fk WalkingParallelPair.zero) PUnit.unit⟩

section Equalizer

variable (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2) (e : ChartDiagram B S hS X.1 Y.1 f.hom)
  (hc : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map (chartLift B S hS f e)).hom)
  {R R' : SmallEtale B S hS X.1} (t s : R ⟶ e.U)
  (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
    (chartLift B S hS f e) (chartLift B S hS f e)) (k : R' ⟶ R)
  (hk : IsSurjective B S hS
    ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map k)).hom)

/-- For a sheaf on the spaces-étale site, the restriction along a surjective morphism is injective.
-/
private theorem injective_map_of_isSurjective {Q : Sheaf (SpacesEtale.topology B S hS X) (Type u)}
    {Z Z' : SpacesEtale B S hS X} (q : Z' ⟶ Z)
    (hq : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map q).hom) :
    Function.Injective (Q.obj.map q.op) := by
  have hlim := isLimitForkOfSurjectiveSingleton B S hS Q.obj Q.property hq
    (IsPullback.of_hasPullback q q)
    (by rw [← Q.obj.map_comp, ← Q.obj.map_comp, ← op_comp, ← op_comp, pullback.condition])
  have : Mono (Q.obj.map q.op) := Fork.IsLimit.mono hlim
  exact (mono_iff_injective _).1 this

include hc in
/-- If $U \to X \times_Y V$ is surjective, the map $(f_*F)(V) \to F(U)$ is injective. -/
theorem injective_modulePushforwardCounitApp :
    Function.Injective (modulePushforwardCounitApp B S hS f F e) := by
  intro x y hxy
  rw [modulePushforwardCounitApp_eq_ran, modulePushforwardCounitApp_eq_ran] at hxy
  have h1 := (bijective_comparisonAdjunction_counit (moduleSetSheaf B S hS X F) (op e.U)).1 hxy
  have h2 := injective_map_of_isSurjective (Q := (smallEtaleComparisonRan B S hS X).obj
    (moduleSetSheaf B S hS X F)) _ hc h1
  exact (bijective_smallEtaleDirectImageRanIso f (moduleSetSheaf B S hS X F) (op e.V)).1 h2

/-- The isomorphism of the right Kan extension of a sheaf with the sheaf on étale charts commutes
with restriction. -/
private theorem comparisonAdjunction_counit_naturality
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    {U U' : SmallEtale B S hS X.1} (m : U' ⟶ U)
    (y : ((smallEtaleComparisonRan B S hS X).obj G).obj.obj
      (op ((comparisonFunctor B S hS X).obj U))) :
    ((comparisonAdjunction B S hS X).counit.app G).hom.app (op U')
        (((smallEtaleComparisonRan B S hS X).obj G).obj.map ((comparisonFunctor B S hS X).map m).op
          y) =
      G.obj.map m.op (((comparisonAdjunction B S hS X).counit.app G).hom.app (op U) y) :=
  NatTrans.naturality_apply ((comparisonAdjunction B S hS X).counit.app G).hom m.op y

include hc hR hk in
/-- Let $U \to X \times_Y V$ and $R' \to U \times_{X \times_Y V} U$ be surjective. A section of $F$
over $U$ with equal pullbacks to $R'$ comes from a section of $f_*F$ over $V$. -/
theorem exists_modulePushforwardCounitApp_eq (p : (moduleSetSheaf B S hS X F).obj.obj (op e.U))
    (hp : (moduleSetSheaf B S hS X F).obj.map k.op ((moduleSetSheaf B S hS X F).obj.map t.op p) =
      (moduleSetSheaf B S hS X F).obj.map k.op ((moduleSetSheaf B S hS X F).obj.map s.op p)) :
    ∃ x, modulePushforwardCounitApp B S hS f F e x = p := by
  let G := moduleSetSheaf B S hS X F
  let PR := (smallEtaleComparisonRan B S hS X).obj G
  let ε := (comparisonAdjunction B S hS X).counit.app G
  obtain ⟨y, hy⟩ := (bijective_comparisonAdjunction_counit G (op e.U)).2 p
  have hk' : Function.Injective (fun z ↦ ε.hom.app (op R')
      (PR.obj.map ((comparisonFunctor B S hS X).map k).op z)) :=
    (bijective_comparisonAdjunction_counit G (op R')).1.comp
      (injective_map_of_isSurjective (Q := PR) _ hk)
  have key : ∀ m : R ⟶ e.U, ε.hom.app (op R') (PR.obj.map ((comparisonFunctor B S hS X).map k).op
      (PR.obj.map ((comparisonFunctor B S hS X).map m).op y)) = G.obj.map k.op (G.obj.map m.op p) :=
    fun m ↦ (comparisonAdjunction_counit_naturality G k _).trans (congrArg (G.obj.map k.op)
      ((comparisonAdjunction_counit_naturality G m y).trans (congrArg (G.obj.map m.op) hy)))
  have hts : PR.obj.map ((comparisonFunctor B S hS X).map t).op y =
      PR.obj.map ((comparisonFunctor B S hS X).map s).op y :=
    hk' ((key t).trans (hp.trans (key s).symm))
  obtain ⟨z, hz⟩ := exists_map_eq_of_isSurjective (Q := PR) hc hR y hts
  obtain ⟨x, hx⟩ := (bijective_smallEtaleDirectImageRanIso f G (op e.V)).2 z
  exact ⟨x, (modulePushforwardCounitApp_eq_ran f F e x).trans <|
    (congrArg (fun z' ↦ ε.hom.app (op e.U) (PR.obj.map (chartLift B S hS f e).op z')) hx).trans <|
      (congrArg (ε.hom.app (op e.U)) hz).trans hy⟩

end Equalizer

end AlgebraicGeometry.Space
