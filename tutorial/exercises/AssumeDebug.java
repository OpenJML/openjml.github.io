// openjml --esc AssumeDebug.java
public class AssumeDebug {
    private /*@ spec_public @*/ int a;
    private /*@ spec_public @*/ int b;

    /** swap without using a temporary variable **/
    public void swap(int x, int y) {
        // add an assume statement (or several) below
        
        a = x;
        b = y;
        //@ assert a == x && b == y;

        a = a + b;
        b = a - b;
        a = a - b;

        //@ assert a == y && b == x;
    }
}
