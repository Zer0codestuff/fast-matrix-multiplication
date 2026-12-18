#----------------------------------------------------------------
# Generated CMake target import file for configuration "Release".
#----------------------------------------------------------------

# Commands may need to know the format version.
set(CMAKE_IMPORT_FILE_VERSION 1)

# Import target "cryptominisat5" for configuration "Release"
set_property(TARGET cryptominisat5 APPEND PROPERTY IMPORTED_CONFIGURATIONS RELEASE)
set_target_properties(cryptominisat5 PROPERTIES
  IMPORTED_LOCATION_RELEASE "${_IMPORT_PREFIX}/lib/libcryptominisat5.5.11.dylib"
  IMPORTED_SONAME_RELEASE "@rpath/libcryptominisat5.5.11.dylib"
  )

list(APPEND _cmake_import_check_targets cryptominisat5 )
list(APPEND _cmake_import_check_files_for_cryptominisat5 "${_IMPORT_PREFIX}/lib/libcryptominisat5.5.11.dylib" )

# Commands beyond this point should not need to know the version.
set(CMAKE_IMPORT_FILE_VERSION)
