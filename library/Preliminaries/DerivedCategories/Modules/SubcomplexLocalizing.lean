/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.DerivedCategories.DirectedColimitClosure
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.UnionOfSubcomplexes

/-!
# Subcomplexes and localizing subcategories of `D(R)`

Let `M` be a complex of modules over a ring `R` and `P` a triangulated subcategory of `D(R)` closed
under coproducts.  If the subcomplexes of a directed family lie in `P`, so does their union; if `N`
and `N' / N` lie in `P`, for subcomplexes `N ≤ N'` of `M`, so does `N'`.

## Main definitions

* `DCAG.SubcomplexEnlargement.subquotientShortComplex`: the sequence `0 ⟶ N ⟶ N' ⟶ N' / N ⟶ 0`.

## Main results

* `DCAG.SubcomplexEnlargement.shortExact_subquotientShortComplex`
* `DCAG.SubcomplexEnlargement.prop_Q_obj_toComplex_of_directed`

## Tags

derived category, localizing subcategory, subcomplex
-/

@[expose] public section

universe u w

open CategoryTheory Limits Pretriangulated

namespace DCAG.SubcomplexEnlargement

variable {R : Type u} [Ring R] {M : CochainComplex (ModuleCat.{u} R) ℤ}

noncomputable section

/-- The quotient `N' / N` for subcomplexes `N ≤ N'` of a complex of modules. -/
def subquotient (N N' : SubcomplexFamily M) (_h : N ≤ N') : CochainComplex (ModuleCat.{u} R) ℤ where
  X i := ModuleCat.of R (N'.1 i ⧸ (N.1 i).submoduleOf (N'.1 i))
  d i j := ModuleCat.ofHom (Submodule.mapQ _ _ (N'.toComplex.d i j).hom fun x hx ↦ N.2 i j x hx)
  shape i j hij := by
    ext x
    exact congrArg (Submodule.mkQ ((N.1 j).submoduleOf (N'.1 j))) (congrArg
      (fun g : N'.toComplex.X i ⟶ N'.toComplex.X j ↦ g x) (N'.toComplex.shape i j hij))
  d_comp_d' i j k _ _ := by
    ext x
    exact congrArg (Submodule.mkQ ((N.1 k).submoduleOf (N'.1 k))) (congrArg
      (fun g : N'.toComplex.X i ⟶ N'.toComplex.X k ↦ g x) (N'.toComplex.d_comp_d i j k))

/-- The sequence `0 ⟶ N ⟶ N' ⟶ N' / N ⟶ 0` for subcomplexes `N ≤ N'` of a complex of modules. -/
def subquotientShortComplex (N N' : SubcomplexFamily M) (h : N ≤ N') :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) where
  X₁ := N.toComplex
  X₂ := N'.toComplex
  X₃ := subquotient N N' h
  f := SubcomplexFamily.map h
  g := { f i := ModuleCat.ofHom (Submodule.mkQ _) }
  zero := by
    ext i x
    exact (Submodule.Quotient.mk_eq_zero _).2 x.2

/-- The sequence `0 ⟶ N ⟶ N' ⟶ N' / N ⟶ 0` is exact. -/
theorem shortExact_subquotientShortComplex (N N' : SubcomplexFamily M) (h : N ≤ N') :
    (subquotientShortComplex N N' h).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
        ⟨⟨x.1, (Submodule.Quotient.mk_eq_zero ((N.1 i).submoduleOf (N'.1 i))).1 hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 (Submodule.inclusion_injective (h i))
      epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }

/-- The map `N' / N ⟶ K' / K` for subcomplexes `N ≤ K` and `N' ≤ K'` of a complex of modules. -/
def subquotientMap {N N' K K' : SubcomplexFamily M} (h : N ≤ N') (k : K ≤ K') (hN : N ≤ K)
    (hN' : N' ≤ K') : subquotient N N' h ⟶ subquotient K K' k where
  f i := ModuleCat.ofHom (Submodule.mapQ _ _ (Submodule.inclusion (hN' i)) fun _ hx ↦ hN i hx)
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- The map `N' / N ⟶ K' / K` is an isomorphism if `N' ∩ K = N` and `N' + K = K'`. -/
theorem isIso_subquotientMap {N N' K K' : SubcomplexFamily M} (h : N ≤ N') (k : K ≤ K')
    (hN : N ≤ K) (hN' : N' ≤ K') (hinj : ∀ i, ∀ x ∈ N'.1 i, x ∈ K.1 i → x ∈ N.1 i)
    (hsurj : ∀ i, ∀ x ∈ K'.1 i, ∃ y ∈ N'.1 i, x - y ∈ K.1 i) :
    IsIso (subquotientMap h k hN hN') := by
  have (i : ℤ) : IsIso ((subquotientMap h k hN hN').f i) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun x ↦ ?_⟩
    · refine (injective_iff_map_eq_zero ((subquotientMap h k hN hN').f i).hom).2 fun x hx ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 (hinj i x.1 x.2 ((Submodule.Quotient.mk_eq_zero
        ((K.1 i).submoduleOf (K'.1 i))).1 hx))
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, hy, hxy⟩ := hsurj i x.1 x.2
      exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, ((Submodule.Quotient.eq
        ((K.1 i).submoduleOf (K'.1 i)) (x := x) (y := ⟨y, hN' i hy⟩)).2 hxy).symm⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The whole complex as a subcomplex of itself. -/
def SubcomplexFamily.top (M : CochainComplex (ModuleCat.{u} R) ℤ) : SubcomplexFamily M :=
  ⟨fun _ ↦ ⊤, fun _ _ _ _ ↦ trivial⟩

/-- The whole complex as a subcomplex of itself is the complex. -/
def SubcomplexFamily.topIso (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (SubcomplexFamily.top M).toComplex ≅ M :=
  HomologicalComplex.Hom.isoOfComponents fun _ ↦ Submodule.topEquiv.toModuleIso

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R))) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]

/-- If `N` and `N' / N` lie in a triangulated subcategory of `D(R)`, so does `N'`. -/
theorem prop_Q_obj_toComplex_of_subquotient (N N' : SubcomplexFamily M) (h : N ≤ N')
    (hN : P (DerivedCategory.Q.obj N.toComplex))
    (hq : P (DerivedCategory.Q.obj (subquotient N N' h))) :
    P (DerivedCategory.Q.obj N'.toComplex) :=
  P.ext_of_isTriangulatedClosed₂ _ (DerivedCategory.triangleOfSES_distinguished
    (shortExact_subquotientShortComplex N N' h)) hN hq

/-- If a subcomplex `N` of `M` and the quotient `M / N` lie in a triangulated subcategory of `D(R)`,
so does `M`. -/
theorem prop_Q_obj_of_subquotient_top (N : SubcomplexFamily M)
    (hN : P (DerivedCategory.Q.obj N.toComplex))
    (hq : P (DerivedCategory.Q.obj (subquotient N (.top M) fun _ ↦ le_top))) :
    P (DerivedCategory.Q.obj M) :=
  P.prop_of_iso (DerivedCategory.Q.mapIso (SubcomplexFamily.topIso M))
    (prop_Q_obj_toComplex_of_subquotient P N _ _ hN hq)

variable [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]

/-- If a complex is the union of a directed family of subcomplexes that lie in a localizing
subcategory of `D(R)`, then it lies in this subcategory. -/
theorem prop_Q_obj_of_directed {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (F : J → SubcomplexFamily M) (hF : Monotone F) (hcover : ∀ i (x : M.X i), ∃ j, x ∈ (F j).1 i)
    (hP : ∀ j, P (DerivedCategory.Q.obj (F j).toComplex)) : P (DerivedCategory.Q.obj M) := by
  have (I : Type u) :
      PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := ModuleCat.{u} R)) :=
    DerivedCategory.preservesColimitsOfShape_discrete_Q_of_enoughInjectives _ I
  exact P.prop_of_iso (DerivedCategory.Q.mapIso
    ((colimit.isColimit _).coconePointUniqueUpToIso (familyIsColimit F hF hcover)))
    (DerivedCategory.prop_Q_obj_colimit_of_isDirectedOrder P (familyDiagram F hF) hP)

/-- **Unions of directed families of subcomplexes**: if the members of a directed family of
subcomplexes lie in a localizing subcategory of `D(R)`, so does their union. -/
theorem prop_Q_obj_toComplex_of_directed {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (F : J → SubcomplexFamily M) (hF : Monotone F) (N : SubcomplexFamily M) (hN : ∀ j, F j ≤ N)
    (hcover : ∀ i, ∀ x ∈ N.1 i, ∃ j, x ∈ (F j).1 i)
    (hP : ∀ j, P (DerivedCategory.Q.obj (F j).toComplex)) :
    P (DerivedCategory.Q.obj N.toComplex) := by
  let G (j : J) : SubcomplexFamily N.toComplex :=
    ⟨fun i ↦ ((F j).1 i).submoduleOf (N.1 i), fun i k x hx ↦ (F j).2 i k x.1 hx⟩
  let e (j : J) : (G j).toComplex ≅ (F j).toComplex :=
    HomologicalComplex.Hom.isoOfComponents fun i ↦
      (Submodule.submoduleOfEquivOfLe (hN j i)).toModuleIso
  exact prop_Q_obj_of_directed P G (fun _ _ h i _ hx ↦ hF h i hx)
    (fun i x ↦ hcover i x.1 x.2) fun j ↦ P.prop_of_iso (DerivedCategory.Q.mapIso (e j).symm) (hP j)

end

end DCAG.SubcomplexEnlargement
