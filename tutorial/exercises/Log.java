// openjml --esc Log.java
public class Log {
    private /*@ spec_public @*/ String text = "";

    //@ assignable text;
    //@ ensures text.equals(\old(text + s));
    public void add(String s) {
        text += s;
        //@ assume text.equals(\old(text + s));  // temporary
    }

    public void test() {
        Log l = new Log();
        l.add("something");        
        int oldlen = l.text.length();
        l.add("something else");
        //@ assert oldlen <= l.text.length();
    }

}
