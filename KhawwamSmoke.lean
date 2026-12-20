import KhawwamCurveProbe
open OldestOpen.Khawwam.Abel

-- Outputs are regression checks. These commands provide no evidence for the
-- arithmetic identification or level hypotheses.
#eval (b26 1, b27 1)
#eval (tableLevel 1, tableLevel (-432), tableLevel (-2))
#eval (List.range 14).map (coeff 1)
#eval (List.range 14).map (coeff (-432))
#eval (lengthAt 36 2, lengthAt 27 2)
#eval (test 1 36 2, test (-432) 27 2)
#eval (test 1 36 0, test (-432) 27 0)
#print axioms coeff_agrees
#print axioms dual_small
#print axioms main_error
#print axioms center_error
#print axioms probe_code
#print axioms run26
#print axioms run27
