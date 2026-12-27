/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.SheafExtCocycle
public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyCocycle

/-!
# Restriction of sections of sheaf Ext, through cocycles

Let $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ be affine open subsets of a
scheme $X$ and $E, F \in D(\mathcal{O}_X)$, represented by a complex $A$ and a K-injective complex
$I$.  The section of $\mathcal{E}xt^q(E, F)$ over $U$ defined by a cocycle of sections of
$\mathcal{H}om^\bullet(A, I)$ restricts to the section over $U'$ defined by the restricted cocycle,
and the morphism $E|_U \to F|_U[q]$ which the cocycle defines is described on local sections.

## Main definitions

* `FourierMukai.CompleteIntersection.sectionsChart`: the functor $N \mapsto \Gamma(U, N)$.
* `FourierMukai.CompleteIntersection.sectionsChartRestrict`: the restriction
  $\Gamma(U, N) \to \Gamma(U', N)$.
* `FourierMukai.CompleteIntersection.cocycleOfCycle`: the cocycle of
  $\operatorname{Hom}^\bullet(A|_U, I|_U)$ defined by a cocycle of sections over $U$.

## Main results

* `FourierMukai.CompleteIntersection.sectionsChartRestrict_sheafExtSectionOfCocycle`: the
  restriction of the section defined by a cocycle.
* `FourierMukai.CompleteIntersection.homRestrictOfCocycle_homologyπ` and
  `FourierMukai.CompleteIntersection.cocycleOfCycle_v_app`: the morphism defined by a cocycle.

## References

* [Lan26l], §2.6
* [Stacks, Tag 08DL]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CochainComplex.HomComplex
open Stacks.Cohomology.RightDerivedCoEdge
open Stacks.SheafOfModules (ringedSite)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

variable {X : Scheme.{u}} {E F : DerivedCategory X.Modules}
  {A I : CochainComplex X.Modules ℤ} [hI : I.IsKInjective]
  (eA : DerivedCategory.Q.obj A ≅ E) (eI : DerivedCategory.Q.obj I ≅ F)

/-- For representatives $A$ of $E$ and $I$ of $F$, with $I$ K-injective, the complex
$\mathcal{H}om^\bullet(A, I)$ represents $R\mathcal{H}om(E, F)$. -/
def derivedSheafHomModelIso : DerivedCategory.Q.obj (homComplex A I) ≅
    ((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F :=
  (@RingedSite.derivedSheafHomModelIso (ringedSite X.sheaf) E F A I hI eA eI).symm

/-- For representatives $A$ of $E$ and $I$ of $F$, with $I$ K-injective, the map from the sheaf of
$q$-cocycles of $\mathcal{H}om^\bullet(A, I)$ to $\mathcal{E}xt^q(E, F)$. -/
def cyclesToSheafExt (q : ℤ) : (homComplex A I).cycles q ⟶
    Stacks.SheafOfModules.derivedSheafExt X.sheaf E F q :=
  (homComplex A I).homologyπ q ≫ (DerivedCategory.homologyFunctorFactors X.Modules q).inv.app _ ≫
    (DerivedCategory.homologyFunctor X.Modules q).map (derivedSheafHomModelIso eA eI).hom

/-- For an open immersion $j \colon U = \operatorname{Spec}(R) \to X$, the functor $N \mapsto
\Gamma(U, N)$ to $R$-modules.  It is an abbreviation so that the lemmas on its two factors apply. -/
abbrev sectionsChart {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j] :
    X.Modules ⥤ ModuleCat.{u} R :=
  Scheme.Modules.restrictFunctor j ⋙ globalSectionsOver (𝟙 (Spec R))

variable (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j] (q : ℤ)

/-- For a complex $M$ of modules on $X$, the complex of $R$-modules $\Gamma(U, M)$.  It is an
abbreviation, so that the instances for complexes of modules (homology, quasi-isomorphisms)
apply. -/
abbrev sectionsComplex (M : CochainComplex X.Modules ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictComplex j M)

/-- The $q$-cocycles of the complex $\Gamma(U, M)$ are the sections over $U$ of the sheaf of
$q$-cocycles of $M$. -/
def cyclesSectionsIso (M : CochainComplex X.Modules ℤ) :
    (sectionsComplex R j M).cycles q ≅ (sectionsChart j).obj (M.cycles q) :=
  Stacks.Homology.cyclesCompIso (Scheme.Modules.restrictFunctor j)
    (globalSectionsOver (𝟙 (Spec R))) M q

/-- The isomorphism `cyclesSectionsIso` is compatible with the inclusions of cocycles. -/
theorem cyclesSectionsIso_hom_comp (M : CochainComplex X.Modules ℤ) :
    (cyclesSectionsIso R j q M).hom ≫ (sectionsChart j).map (M.iCycles q) =
      (sectionsComplex R j M).iCycles q :=
  Stacks.Homology.cyclesCompIso_hom_comp_map_iCycles (Scheme.Modules.restrictFunctor j)
    (globalSectionsOver (𝟙 (Spec R))) M q

/-- The pasting used for the section defined by a cocycle. -/
private lemma comp_eq_of_map_comp_eq {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {a b : D} {p q r s t : C} {x : a ⟶ b} {y : b ⟶ G.obj q} {z : a ⟶ G.obj p} {f : p ⟶ q}
    {g : q ⟶ r} {h : r ⟶ s} {k : p ⟶ t} {l : t ⟶ s} (h₁ : x ≫ y = z ≫ G.map f)
    (h₂ : f ≫ g ≫ h = k ≫ l) : x ≫ (y ≫ G.map g) ≫ G.map h = (z ≫ G.map k) ≫ G.map l := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← G.map_comp, ← G.map_comp, h₂, G.map_comp]

/-- The section of $\mathcal{E}xt^q(E, F)$ over $U$ defined by a cocycle of sections over $U$ of
$\mathcal{H}om^\bullet(A, I)$ is the image of this section of the sheaf of cocycles under
`cyclesToSheafExt`. -/
theorem homologyπ_comp_sheafExtSectionOfCocycle :
    (sectionsComplex R j (homComplex A I)).homologyπ q ≫ sheafExtSectionOfCocycle eA eI R j q =
      (cyclesSectionsIso R j q (homComplex A I)).hom ≫
        (sectionsChart j).map (cyclesToSheafExt eA eI q) :=
  comp_eq_of_map_comp_eq (globalSectionsOver (𝟙 (Spec R)))
    (homologyπ_comp_homologyToMapHomology (globalSectionsOver (𝟙 (Spec R)))
      (restrictHomComplex j A I) q)
    (DerivedCategoryB.homologyπ_comp_mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor j) q (derivedSheafHomModelIso eA eI))

/-- The cocycle of $\operatorname{Hom}^\bullet(A|_U, I|_U)$ defined by a cocycle of sections over
$U$ of $\mathcal{H}om^\bullet(A, I)$. -/
def cocycleOfCycle (A I : CochainComplex X.Modules ℤ)
    (c : (sectionsComplex R j (homComplex A I)).cycles q) :
    Cocycle (restrictComplex j A) (restrictComplex j I) q :=
  RingedSite.cocycleOfSection (ringedSite (Spec R).sheaf) (T := (⊤ : Opens (Spec R).toTopCat))
    isTerminalTop ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝟙 (Spec R) : Spec R ⟶ Spec R).appTop).hom
    (restrictComplex j A) (restrictComplex j I) q
    (HomologicalComplex.cyclesMap (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (homComplexRestrictMap j A I)) q c)

omit hI in
/-- The morphism $E|_U \to F|_U[q]$ defined by the class of a cocycle of sections over $U$ of
$\mathcal{H}om^\bullet(A, I)$ is the class of the morphism of complexes $A|_U \to I|_U[q]$ defined
by `cocycleOfCycle`. -/
theorem homRestrictOfCocycle_homologyπ (c : (sectionsComplex R j (homComplex A I)).cycles q) :
    homRestrictOfCocycle eA eI R j q ((sectionsComplex R j (homComplex A I)).homologyπ q c) =
      (restrictComplexIso R j eA).inv ≫
        (DerivedCategory.Q.map (Cocycle.equivHomShift.symm (cocycleOfCycle R j q A I c)) ≫
          (DerivedCategory.Q.commShiftIso q).hom.app _) ≫
          (CategoryTheory.shiftFunctor _ q).map (restrictComplexIso R j eI).hom := by
  have h := RingedSite.homOfHomologySections_homologyπ (ringedSite (Spec R).sheaf)
    (T := (⊤ : Opens (Spec R).toTopCat)) isTerminalTop
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝟙 (Spec R) : Spec R ⟶ Spec R).appTop).hom
    (restrictComplex j A) (restrictComplex j I) q
    (HomologicalComplex.cyclesMap (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (homComplexRestrictMap j A I)) q c)
  have h2 : homologyHomComplexRestrictMap R j q A I
      ((sectionsComplex R j (homComplex A I)).homologyπ q c) =
      (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (homComplex (restrictComplex j A) (restrictComplex j I))).homologyπ q
        (HomologicalComplex.cyclesMap (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (homComplexRestrictMap j A I)) q c) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (homComplexRestrictMap j A I)) q) c
  rw [homRestrictOfCocycle, h2]
  exact whisker_eq _ (eq_whisker h _)

omit hI in
/-- The components of `cocycleOfCycle` on local sections: over an open subset $V$ of $U$ the cocycle
defined by a section $c$ over $U$ is the local homomorphism $c$. -/
theorem cocycleOfCycle_v_app (c : (sectionsComplex R j (homComplex A I)).cycles q) (p p' : ℤ)
    (hp : p + q = p') (V : (Spec R).Opens) (x : (A.X p).val.obj (op (j ''ᵁ V))) :
    (((cocycleOfCycle R j q A I c : Cochain (restrictComplex j A) (restrictComplex j I) q).v p p'
      hp).val.app (op V)) x =
    ((AddCommGrpCat.Hom.hom (((RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).sectionsIso
      (j ''ᵁ ⊤)).hom.f q) ((sectionsComplex R j (homComplex A I)).iCycles q c)).v p p' hp).val.app
        (op (Over.mk (j.opensFunctor.map (homOfLE le_top)))) x := by
  refine (RingedSite.cocycleOfSection_v_app (ringedSite (Spec R).sheaf)
    (T := (⊤ : Opens (Spec R).toTopCat)) isTerminalTop
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝟙 (Spec R) : Spec R ⟶ Spec R).appTop).hom
    (restrictComplex j A) (restrictComplex j I) q _ p p' hp V x).trans ?_
  have h2 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (homComplexRestrictMap j A I)) q) c
  have h3 := j.restrictHomComplexMap_apply A I ⊤ q p p' hp
    ((sectionsComplex R j (homComplex A I)).iCycles q c) (Z := V) (homOfLE le_top) x
  rw [← homComplexRestrictMap_eq] at h3
  refine Eq.trans ?_ h3
  exact congrArg (fun z ↦ ((AddCommGrpCat.Hom.hom (((RingedSite.sheafHomComplex
    (ringedSite (Spec R).sheaf) (restrictComplex j A) (restrictComplex j I)).sectionsIso
      ⊤).hom.f q) z).v p p' hp).val.app (op (Over.mk (homOfLE le_top))) x) h2

variable {R} {R' : CommRingCat.{u}} (j' : Spec R' ⟶ X) [IsOpenImmersion j'] (a : R ⟶ R')
  (ha : Spec.map a ≫ j = j')

/-- For open immersions $j \colon U = \operatorname{Spec}(R) \to X$ and $j' \colon U' =
\operatorname{Spec}(R') \to X$ and a ring map $a \colon R \to R'$ with $j \circ
\operatorname{Spec}(a) = j'$, the restriction $\Gamma(U, N) \to \Gamma(U', N)$. -/
def sectionsChartRestrict (N : X.Modules) : (sectionsChart j).obj N →+ (sectionsChart j').obj N :=
  (N.presheaf.map (homOfLE (show j' ''ᵁ ⊤ ≤ j ''ᵁ ⊤ by
    subst ha; rintro _ ⟨x, -, rfl⟩; exact ⟨Spec.map a x, trivial, by simp⟩)).op).hom

include ha in
/-- With $j \circ \operatorname{Spec}(a) = j'$, the image $U'$ of $j'$ is contained in the image $U$
of $j$. -/
theorem image_top_le_of_specMap_comp_eq : j' ''ᵁ ⊤ ≤ j ''ᵁ ⊤ := by
  subst ha
  rintro _ ⟨x, -, rfl⟩
  exact ⟨Spec.map a x, trivial, by simp⟩

/-- The map `sectionsChartRestrict` is the restriction map of the presheaf $N$. -/
theorem sectionsChartRestrict_apply (N : X.Modules) (s : (sectionsChart j).obj N) :
    sectionsChartRestrict j j' a ha N s =
      (N.presheaf.map (homOfLE (image_top_le_of_specMap_comp_eq j j' a ha)).op).hom s :=
  rfl

/-- The restriction of sections is natural in the module. -/
theorem sectionsChartRestrict_naturality {N N' : X.Modules} (f : N ⟶ N')
    (s : (sectionsChart j).obj N) :
    sectionsChartRestrict j j' a ha N' ((sectionsChart j).map f s) =
      (sectionsChart j').map f (sectionsChartRestrict j j' a ha N s) :=
  (ConcreteCategory.congr_hom (f.mapPresheaf.naturality _) s).symm

/-- Sections over $U$ of a monomorphism of modules are injective. -/
theorem sectionsChart_map_injective {N N' : X.Modules} (f : N ⟶ N') [Mono f] :
    Function.Injective ((sectionsChart j).map f) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- Let $c$ be a cocycle of sections over $U$ of $\mathcal{H}om^\bullet(A, I)$ and $c'$ its
restriction to $U' \subseteq U$.  The section of $\mathcal{E}xt^q(E, F)$ over $U$ defined by $c$
restricts to the section over $U'$ defined by $c'$. -/
theorem sectionsChartRestrict_sheafExtSectionOfCocycle
    (c : (sectionsComplex R j (homComplex A I)).cycles q)
    (c' : (sectionsComplex R' j' (homComplex A I)).cycles q)
    (hc : sectionsChartRestrict j j' a ha _ ((sectionsComplex R j (homComplex A I)).iCycles q c) =
      (sectionsComplex R' j' (homComplex A I)).iCycles q c') :
    sectionsChartRestrict j j' a ha _ (sheafExtSectionOfCocycle eA eI R j q
        ((sectionsComplex R j (homComplex A I)).homologyπ q c)) =
      sheafExtSectionOfCocycle eA eI R' j' q
        ((sectionsComplex R' j' (homComplex A I)).homologyπ q c') := by
  have h1 := ConcreteCategory.congr_hom (homologyπ_comp_sheafExtSectionOfCocycle eA eI R j q) c
  have h2 := ConcreteCategory.congr_hom (homologyπ_comp_sheafExtSectionOfCocycle eA eI R' j' q) c'
  have h3 := ConcreteCategory.congr_hom (cyclesSectionsIso_hom_comp R j q (homComplex A I)) c
  have h4 := ConcreteCategory.congr_hom (cyclesSectionsIso_hom_comp R' j' q (homComplex A I)) c'
  have h5 : sectionsChartRestrict j j' a ha _ ((cyclesSectionsIso R j q (homComplex A I)).hom c) =
      (cyclesSectionsIso R' j' q (homComplex A I)).hom c' := by
    apply sectionsChart_map_injective j' ((homComplex A I).iCycles q)
    rw [← sectionsChartRestrict_naturality]
    exact (congrArg _ h3).trans (hc.trans h4.symm)
  refine (congrArg _ h1).trans ?_
  refine (sectionsChartRestrict_naturality j j' a ha (cyclesToSheafExt eA eI q) _).trans ?_
  exact (congrArg _ h5).trans h2.symm

end FourierMukai.CompleteIntersection
