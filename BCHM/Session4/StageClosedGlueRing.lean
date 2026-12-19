module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
open Function

namespace BCHM.BPF

/-- Two sections on closed pieces of an affine scheme glue when they
agree on the scheme-theoretic intersection. The kernel on the union is
the intersection of the two piece kernels. -/
theorem affineClosedGlue
    {R S A B C : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    (g : R →+* S) (a : R →+* A) (b : R →+* B) (u : A →+* C) (v : B →+* C)
    (a' : S →+* A) (b' : S →+* B)
    (hg : Surjective g) (ha : Surjective a) (hb : Surjective b)
    (hga : a'.comp g = a) (hgb : b'.comp g = b) (hcomm : u.comp a = v.comp b)
    (hinter : RingHom.ker (u.comp a) = RingHom.ker a ⊔ RingHom.ker b)
    (hunion : RingHom.ker g = RingHom.ker a ⊓ RingHom.ker b)
    (x : A) (y : B) (hc : u x = v y) :
    ∃! z : S, a' z = x ∧ b' z = y := by
  obtain ⟨X,rfl⟩ := ha x
  obtain ⟨Y,rfl⟩ := hb y
  have h : X-Y ∈ RingHom.ker a ⊔ RingHom.ker b := by
    rw [← hinter,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact hc.trans (congrArg (fun f : R →+* C => f Y) hcomm).symm
  obtain ⟨c,hc,d,hd,hcd⟩ := Submodule.mem_sup.mp h
  have hX : a (X-c) = a X := by
    rw [map_sub,RingHom.mem_ker.mp hc,sub_zero]
  have hY : b (X-c) = b Y := by
    have he : X-c = Y+d := calc
      X-c = (X-Y)-c+Y := by abel
      _ = Y+d := by rw [← hcd,add_sub_cancel_left,add_comm]
    rw [he,map_add,RingHom.mem_ker.mp hd,add_zero]
  refine ⟨g (X-c),?_,?_⟩
  · exact ⟨(congrArg (fun f : R →+* A => f (X-c)) hga).trans hX,
      (congrArg (fun f : R →+* B => f (X-c)) hgb).trans hY⟩
  intro z hz
  obtain ⟨Z,rfl⟩ := hg z
  have haZ : a Z = a X := (congrArg (fun f : R →+* A => f Z) hga).symm.trans hz.1
  have hbZ : b Z = b Y := (congrArg (fun f : R →+* B => f Z) hgb).symm.trans hz.2
  have he : Z-(X-c) ∈ RingHom.ker g := by
    rw [hunion]
    exact ⟨by change a _ = 0; rw [map_sub,hX,haZ,sub_self],
      by change b _ = 0; rw [map_sub,hY,hbZ,sub_self]⟩
  exact sub_eq_zero.mp (by simpa only [map_sub] using RingHom.mem_ker.mp he)

end BCHM.BPF
end
