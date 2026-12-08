-- An @[export] under a C name the toolchain's code calls, which the linker may take in place of the toolchain's.
import Tazuna.Trust

@[export lean_string_append]
def append (a _ : String) : String := a

-- refused append is exported as lean_string_append
#check_tazuna_writes
