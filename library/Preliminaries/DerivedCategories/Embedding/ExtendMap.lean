/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Embedding/ExtendMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Extending a complex commutes with applying a functor degreewise

Let `e : c.Embedding c'` be an embedding of complex shapes and let `F : C ⥤ D` be a functor
preserving zero morphisms between categories with zero objects. Extending a complex along `e`
inserts zero objects in the degrees outside the image of `e`, and `F` carries a zero object to a
zero object, so extending and applying `F` degreewise commute: the two complexes
`((F.mapHomologicalComplex c).obj K).extend e` and `(F.mapHomologicalComplex c').obj (K.extend e)`
are canonically isomorphic, by the identity in the degrees coming from `e` and by the unique map
between zero objects elsewhere.

## Main definitions

* `HomologicalComplex.extendMapXIso`: the degreewise comparison isomorphism, indexed by
  `Option ι` as `HomologicalComplex.extend.X` is.
* `HomologicalComplex.mapHomologicalComplexExtendIso`: the comparison isomorphism of complexes.

## Main results

* `HomologicalComplex.mapHomologicalComplexExtendIso_hom_f`: in a degree `i'` of the form
  `e.f i` the comparison isomorphism is the identity, read through the two canonical degree
  isomorphisms of the extensions.
* `HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality` and
  `HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor`: the comparison
  isomorphism is natural in the complex and in the functor.

## Implementation notes

The degreewise comparison is defined by matching on `Option ι` rather than by transporting along
an equality, so that it is the identity — not merely an `eqToHom` — in the degrees in the image
of `e`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)

/-- The degreewise comparison between the extension of `K` with `F` applied degreewise and `F`
applied degreewise to the extension of `K`: the identity on the degrees of `K`, and the unique
isomorphism of zero objects elsewhere. -/
noncomputable def extendMapXIso : ∀ i : Option ι,
    extend.X ((F.mapHomologicalComplex c).obj K) i ≅ F.obj (extend.X K i)
  | some _ => Iso.refl _
  | none => (extend.isZero_X ((F.mapHomologicalComplex c).obj K) rfl).iso
      (F.map_isZero (extend.isZero_X K rfl))

/-- In a degree of `K` the degreewise comparison is the identity, read through the two canonical
identifications of `HomologicalComplex.extend.X` with the term of the complex. -/
theorem extendMapXIso_hom_some {i : Option ι} {a : ι} (hi : i = some a) :
    (extendMapXIso F K i).hom =
      (extend.XIso ((F.mapHomologicalComplex c).obj K) hi).hom ≫
        F.map (extend.XIso K hi).inv := by
  subst hi
  dsimp only [extendMapXIso, extend.XIso, extend.X, Functor.mapHomologicalComplex, eqToIso,
    Iso.hom, Iso.inv]
  exact ((congrArg₂ (fun x y => x ≫ y) (eqToHom_refl (F.obj (K.X a)) _)
      ((congrArg F.map (eqToHom_refl (K.X a) _)).trans (F.map_id (K.X a)))).trans
    (Category.id_comp _)).symm

/-- The degreewise comparison commutes with the differentials of the two extensions. -/
theorem extendMapXIso_hom_d (i j : Option ι) :
    extend.d ((F.mapHomologicalComplex c).obj K) i j ≫ (extendMapXIso F K j).hom =
      (extendMapXIso F K i).hom ≫ F.map (extend.d K i j) := by
  match i, j with
  | none, _ => simp [extend.d_none_eq_zero _ _ _ rfl]
  | some _, none => simp [extend.d_none_eq_zero' _ _ _ rfl]
  | some a, some b =>
      change extend.d ((F.mapHomologicalComplex c).obj K) (some a) (some b) ≫
          (Iso.refl _).hom =
        (Iso.refl _).hom ≫ F.map (extend.d K (some a) (some b))
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Extending a complex along an embedding of complex shapes commutes with applying a
zero-morphism-preserving functor degreewise. -/
noncomputable def mapHomologicalComplexExtendIso (e : c.Embedding c') :
    ((F.mapHomologicalComplex c).obj K).extend e ≅
      (F.mapHomologicalComplex c').obj (K.extend e) :=
  Hom.isoOfComponents (fun i' => extendMapXIso F K (e.r i'))
    (fun _ _ _ => (extendMapXIso_hom_d F K _ _).symm)

/-- In a degree `i'` in the image of `e` the comparison isomorphism is the identity, read through
the canonical identifications of the two extensions with the term of `K` in degree `i`. -/
theorem mapHomologicalComplexExtendIso_hom_f (e : c.Embedding c') {i : ι} {i' : ι'}
    (h : e.f i = i') :
    (mapHomologicalComplexExtendIso F K e).hom.f i' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom ≫
        F.map (K.extendXIso e h).inv :=
  extendMapXIso_hom_some F K (e.r_eq_some h)

/-- Two morphisms out of an extension agree once they agree in the degrees in the image of `e`. -/
private theorem extend_hom_ext {L : HomologicalComplex D c} {M : HomologicalComplex D c'}
    (e : c.Embedding c') {f g : L.extend e ⟶ M}
    (h : ∀ (a : ι) (i' : ι'), e.f a = i' → f.f i' = g.f i') : f = g := by
  ext i'
  cases hi : e.r i' with
  | none => exact (L.isZero_extend_X' e i' hi).eq_of_src _ _
  | some a => exact h a i' (e.f_eq_of_r_eq_some hi)

/-- The comparison isomorphism is natural in the complex: extending a morphism `f` and then
applying `F` degreewise agrees with applying `F` degreewise and then extending. -/
theorem mapHomologicalComplexExtendIso_inv_naturality {L : HomologicalComplex C c} (f : K ⟶ L)
    (e : c.Embedding c') :
    (F.mapHomologicalComplex c').map (extendMap f e) ≫
        (mapHomologicalComplexExtendIso F L e).inv =
      (mapHomologicalComplexExtendIso F K e).inv ≫
        extendMap ((F.mapHomologicalComplex c).map f) e := by
  rw [← cancel_epi (mapHomologicalComplexExtendIso F K e).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, Iso.comp_inv_eq]
  refine extend_hom_ext e fun a i' h => ?_
  rw [comp_f, comp_f, mapHomologicalComplexExtendIso_hom_f F K e h,
    mapHomologicalComplexExtendIso_hom_f F L e h,
    Functor.mapHomologicalComplex_map_f, extendMap_f f e h,
    extendMap_f ((F.mapHomologicalComplex c).map f) e h]
  simp [← Functor.map_comp]

end HomologicalComplex

end
