-- The `main` an executable runs, defined in a module the root imports rather than in the root.
def main : IO Unit := IO.FS.removeFile "a"
